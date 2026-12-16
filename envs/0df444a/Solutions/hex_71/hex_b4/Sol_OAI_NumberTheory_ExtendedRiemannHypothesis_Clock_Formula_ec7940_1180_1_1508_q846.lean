-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1180_1_1508_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:48:44.359563+00:00
-- url     : https://prove2.me/submissions/8f10729e-7264-41cf-b293-21227e1794da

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

local infixl:65 " +ₗ " => RealTerm.add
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

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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

private theorem ec7940_1180_1_15 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (Real.exp (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (Real.exp (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

private theorem ec7940_1180_1_38 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1180_1_15 p).1

private theorem ec7940_1180_1_44 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p))) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1180_1_38 p).2

private theorem ec7940_1180_1_67 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec7940_1180_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_1180_1_60) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_1180_1_60 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1180_1_60

private theorem ec7940_1180_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_1180_1_49) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_1180_1_49 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1180_1_49

private theorem ec7940_1180_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec7940_1180_1_50) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec7940_1180_1_50 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1180_1_50

private theorem ec7940_1180_1_91 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_1180_1_60 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec7940_1180_1_60) (@Nat.cast Real Real.instNatCast n)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_1180_1_60

private theorem ec7940_1180_1_96 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec7940_1180_1_67 (nat_lit 1)

private theorem ec7940_1180_1_98 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec7940_1180_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec7940_1180_1_54

private theorem ec7940_1180_1_112 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec7940_1180_1_54) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec7940_1180_1_54 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec7940_1180_1_54

private theorem ec7940_1180_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec7940_1180_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec7940_1180_1_54

private theorem ec7940_1180_1_119 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_87 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1180_1_87 p)

private theorem ec7940_1180_1_126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_1180_1_87 p)

private theorem ec7940_1180_1_132 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec7940_1180_1_54), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 s ec7940_1180_1_54 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec7940_1180_1_54

private theorem ec7940_1180_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec7940_1180_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec7940_1180_1_54

private theorem ec7940_1180_1_160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1180_1_87 p)

private theorem ec7940_1180_1_167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec7940_1180_1_87 p)

private theorem ec7940_1180_1_186 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec7940_1180_1_188 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec7940_1180_1_179 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec7940_1180_1_179 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec7940_1180_1_179

private theorem ec7940_1180_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_1180_1_50 (ec7940_1180_1_10 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec7940_1180_1_50) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_10 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_1180_1_50 (ec7940_1180_1_10 p)

private theorem ec7940_1180_1_193 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) ec7940_1180_1_131), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 s ec7940_1180_1_131 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1760012) ec7940_1180_1_131

private theorem ec7940_1180_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1180_1_102) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec7940_1180_1_102

private theorem ec7940_1180_1_200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec7940_1180_1_36 p) ec7940_1180_1_57)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_36 p)) ec7940_1180_1_57) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec7940_1180_1_36 p) ec7940_1180_1_57

private theorem ec7940_1180_1_210 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1180_1_102), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 s ec7940_1180_1_102 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec7940_1180_1_102

private theorem ec7940_1180_1_211 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1180_1_102) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec7940_1180_1_102

private theorem ec7940_1180_1_212 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1180_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec7940_1180_1_114

private theorem ec7940_1180_1_215 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec7940_1180_1_125) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec7940_1180_1_125

private theorem ec7940_1180_1_216 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1180_1_114) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec7940_1180_1_114 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec7940_1180_1_114

private theorem ec7940_1180_1_219 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec7940_1180_1_125) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec7940_1180_1_125 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec7940_1180_1_125

private theorem ec7940_1180_1_220 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1180_1_102) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec7940_1180_1_102 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec7940_1180_1_102

private theorem ec7940_1180_1_224 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec7940_1180_1_178 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec7940_1180_1_178 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec7940_1180_1_178

private theorem ec7940_1180_1_230 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) ec7940_1180_1_131) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1760012) ec7940_1180_1_131

private theorem ec7940_1180_1_233 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) ec7940_1180_1_131) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1760012) ec7940_1180_1_131

private theorem ec7940_1180_1_237 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec7940_1180_1_149 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_1180_1_149 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_1180_1_149

private theorem ec7940_1180_1_238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_1180_1_60 (ec7940_1180_1_36 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec7940_1180_1_60) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_36 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_91 (ec7940_1180_1_36 p)

private theorem ec7940_1180_1_239 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) ec7940_1180_1_131) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1760012) ec7940_1180_1_131 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1760012) ec7940_1180_1_131

private theorem ec7940_1180_1_241 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1180_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec7940_1180_1_114

private theorem ec7940_1180_1_248 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec7940_1180_1_125) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec7940_1180_1_125

private theorem ec7940_1180_1_250 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec7940_1180_1_125), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 s ec7940_1180_1_125 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec7940_1180_1_125

private theorem ec7940_1180_1_252 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) ec7940_1180_1_131) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1760012) ec7940_1180_1_131

private theorem ec7940_1180_1_253 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1180_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec7940_1180_1_114

private theorem ec7940_1180_1_254 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec7940_1180_1_125) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec7940_1180_1_125

private theorem ec7940_1180_1_255 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1180_1_102) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec7940_1180_1_102

private theorem ec7940_1180_1_257 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1180_1_114), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 s ec7940_1180_1_114 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec7940_1180_1_114

private theorem ec7940_1180_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_1180_1_34 p)) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_36 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_1180_1_34 p) (ec7940_1180_1_36 p) (ec7940_1180_1_44 p).1

private theorem ec7940_1180_1_340 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec7940_1180_1_345 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_1180_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec7940_1180_1_49) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_34 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_1180_1_49 (ec7940_1180_1_34 p) (ec7940_1180_1_38 p).1

private theorem ec7940_1180_1_398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_84 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LT.lt Real Real.instLT (ec7940_1180_1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_84 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_1180_1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_84 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (ec7940_1180_1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_84 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1180_1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_84 p) → @LE.le Real Real.instLE (ec7940_1180_1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_84 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_84 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_160 p (ec7940_1180_1_84 p)

private theorem ec7940_1180_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) ec7940_1180_1_73)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) ec7940_1180_1_73)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1180_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) ec7940_1180_1_73) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1180_1_167 p ec7940_1180_1_73 ((by decide +kernel))).2

private theorem ec7940_1180_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) ec7940_1180_1_57)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) ec7940_1180_1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec7940_1180_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_87 p) ec7940_1180_1_57) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1180_1_167 p ec7940_1180_1_57 ((by decide +kernel))).2

private theorem ec7940_1180_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec7940_1180_1_410 p) (ec7940_1180_1_36 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_410 p)) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_36 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec7940_1180_1_410 p) (ec7940_1180_1_36 p)

private theorem ec7940_1180_1_450 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1180_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec7940_1180_1_152 Bool.false (nat_lit 1000000) (nat_lit 1) ec7940_1180_1_83

private theorem ec7940_1180_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_438 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_438 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_1180_1_438 p)

private theorem ec7940_1180_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec7940_1180_1_420 p) ec7940_1180_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec7940_1180_1_420 p)) (@Nat.cast Real Real.instNatCast ec7940_1180_1_50)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec7940_1180_1_420 p) ec7940_1180_1_50

private theorem ec7940_1180_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec7940_1180_1_472 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1180_1_472 p))) (ec7940_1180_1_472 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1180_1_472 p)

private theorem ec7940_1180_1_494 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec7940_1180_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec7940_1180_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1180_1_152 ec7940_1180_1_86 Bool.false (nat_lit 1000000) (nat_lit 0) ec7940_1180_1_83

private theorem ec7940_1180_1_496 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec7940_1180_1_139) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec7940_1180_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1180_1_139 ec7940_1180_1_86 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_1180_1_74)

private theorem ec7940_1180_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_1180_1_136 (ec7940_1180_1_84 p)) (ec7940_1180_1_84 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_1180_1_136 (ec7940_1180_1_84 p) Bool.false (nat_lit 4) (nat_lit 1) ec7940_1180_1_88

private theorem ec7940_1180_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_1180_1_149 (ec7940_1180_1_87 p)) (ec7940_1180_1_87 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_237 (ec7940_1180_1_87 p) Bool.false (nat_lit 2) (nat_lit 1) ec7940_1180_1_78

private theorem ec7940_1180_1_500 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec7940_1180_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) ec7940_1180_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_1180_1_136 ec7940_1180_1_86 Bool.false (nat_lit 4) (nat_lit 0) ec7940_1180_1_88

private theorem ec7940_1180_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec7940_1180_1_472 p))) (ec7940_1180_1_472 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (ec7940_1180_1_493 p).2

private theorem ec7940_1180_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_460 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LT.lt Real Real.instLT (ec7940_1180_1_460 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_460 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_1180_1_460 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_460 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (ec7940_1180_1_460 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_460 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1180_1_460 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_87 p) → @LE.le Real Real.instLE (ec7940_1180_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_460 p) → @LE.le Real Real.instLE (ec7940_1180_1_460 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_460 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_87 p) (ec7940_1180_1_460 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_460 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_160 p (ec7940_1180_1_460 p)

private theorem ec7940_1180_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec7940_1180_1_455 p)) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_10 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_1180_1_455 p) (ec7940_1180_1_10 p) (ec7940_1180_1_44 p).2.1

private theorem ec7940_1180_1_572 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495

private theorem ec7940_1180_1_573 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495 ec7940_1180_1_46 ec7940_1180_1_495 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495

private theorem ec7940_1180_1_575 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 ec7940_1180_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 ec7940_1180_1_490) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_54 d) :=
  ec7940_1180_1_113 ec7940_1180_1_490

private theorem ec7940_1180_1_577 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495

private theorem ec7940_1180_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_1180_1_60 (ec7940_1180_1_505 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec7940_1180_1_60) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_505 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_91 (ec7940_1180_1_505 p)

private theorem ec7940_1180_1_581 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 ec7940_1180_1_490 ec7940_1180_1_54 ec7940_1180_1_490 :=
  ec7940_1180_1_132 ec7940_1180_1_490

private theorem ec7940_1180_1_584 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 ec7940_1180_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 ec7940_1180_1_490) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_54 d) :=
  ec7940_1180_1_134 ec7940_1180_1_490

private theorem ec7940_1180_1_608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_602 p) (ec7940_1180_1_602 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1180_1_602 p)

private theorem ec7940_1180_1_651 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570

private theorem ec7940_1180_1_653 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570

private theorem ec7940_1180_1_654 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570

private theorem ec7940_1180_1_656 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570 ec7940_1180_1_122 ec7940_1180_1_570 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570

private theorem ec7940_1180_1_662 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_655 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_655 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1180_1_655

private theorem ec7940_1180_1_665 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_655 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_655 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1180_1_655

private theorem ec7940_1180_1_666 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_655 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_655 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1180_1_655

private theorem ec7940_1180_1_678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec7940_1180_1_621 p) ec7940_1180_1_74)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec7940_1180_1_621 p)) (@Nat.cast Real Real.instNatCast ec7940_1180_1_74)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec7940_1180_1_621 p) ec7940_1180_1_74

private theorem ec7940_1180_1_681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_635 p) ec7940_1180_1_54 (ec7940_1180_1_635 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_132 (ec7940_1180_1_635 p)

private theorem ec7940_1180_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_635 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_635 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_54 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_113 (ec7940_1180_1_635 p)

private theorem ec7940_1180_1_686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_635 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_635 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_54 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_134 (ec7940_1180_1_635 p)

private theorem ec7940_1180_1_693 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 ec7940_1180_1_631 ec7940_1180_1_102 ec7940_1180_1_631 :=
  ec7940_1180_1_210 ec7940_1180_1_631

private theorem ec7940_1180_1_694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_1180_1_149 (ec7940_1180_1_549 p)) (ec7940_1180_1_549 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_237 (ec7940_1180_1_549 p) Bool.false (nat_lit 2) (nat_lit 1) ec7940_1180_1_78

private theorem ec7940_1180_1_696 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 ec7940_1180_1_631 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 ec7940_1180_1_631) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_102 d) :=
  ec7940_1180_1_211 ec7940_1180_1_631

private theorem ec7940_1180_1_697 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 ec7940_1180_1_631 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 ec7940_1180_1_631) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_102 d) :=
  ec7940_1180_1_196 ec7940_1180_1_631

private theorem ec7940_1180_1_698 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 ec7940_1180_1_631 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 ec7940_1180_1_631 d t :=
  ec7940_1180_1_255 ec7940_1180_1_631

private theorem ec7940_1180_1_701 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1180_1_695

private theorem ec7940_1180_1_706 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_695 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1180_1_695

private theorem ec7940_1180_1_711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_643 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_643 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_196 (ec7940_1180_1_643 p)

private theorem ec7940_1180_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_643 p) ec7940_1180_1_102 (ec7940_1180_1_643 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_210 (ec7940_1180_1_643 p)

private theorem ec7940_1180_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_643 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_643 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_211 (ec7940_1180_1_643 p)

private theorem ec7940_1180_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_643 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_643 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_255 (ec7940_1180_1_643 p)

private theorem ec7940_1180_1_716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_710 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_710 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_710 p)

private theorem ec7940_1180_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_710 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_710 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_710 p)

private theorem ec7940_1180_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_659 p) ec7940_1180_1_102 (ec7940_1180_1_659 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_210 (ec7940_1180_1_659 p)

private theorem ec7940_1180_1_728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_659 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_659 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_196 (ec7940_1180_1_659 p)

private theorem ec7940_1180_1_729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_659 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_659 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_255 (ec7940_1180_1_659 p)

private theorem ec7940_1180_1_732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_659 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_659 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_102 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_211 (ec7940_1180_1_659 p)

private theorem ec7940_1180_1_738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_733 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_733 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_733 p)

private theorem ec7940_1180_1_740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_733 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_733 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_733 p)

private theorem ec7940_1180_1_752 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682

private theorem ec7940_1180_1_753 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec7940_1180_1_460 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) (ec7940_1180_1_84 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_1180_1_460 p) (ec7940_1180_1_84 p) Bool.false (nat_lit 4) (nat_lit 0) (ec7940_1180_1_498 p)

private theorem ec7940_1180_1_754 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682 ec7940_1180_1_232 ec7940_1180_1_682 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682

private theorem ec7940_1180_1_755 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682

private theorem ec7940_1180_1_756 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682

private theorem ec7940_1180_1_761 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_757 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_757 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_757 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1180_1_757

private theorem ec7940_1180_1_762 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_757 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_757 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1180_1_757

private theorem ec7940_1180_1_763 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1180_1_757

private theorem ec7940_1180_1_765 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_757 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1180_1_757

private theorem ec7940_1180_1_769 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_757 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_757 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1180_1_757

private theorem ec7940_1180_1_771 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_120 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709

private theorem ec7940_1180_1_777 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707

private theorem ec7940_1180_1_779 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709 ec7940_1180_1_120 ec7940_1180_1_709 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709

private theorem ec7940_1180_1_780 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707 ec7940_1180_1_110 ec7940_1180_1_707 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707

private theorem ec7940_1180_1_782 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709

private theorem ec7940_1180_1_783 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707

private theorem ec7940_1180_1_784 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707

private theorem ec7940_1180_1_785 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_120 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709

private theorem ec7940_1180_1_786 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_774 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_774 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1180_1_774

private theorem ec7940_1180_1_787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p) ec7940_1180_1_97 (ec7940_1180_1_718 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p)

private theorem ec7940_1180_1_788 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_774 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_774 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1180_1_774

private theorem ec7940_1180_1_789 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_778 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_778 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1180_1_778

private theorem ec7940_1180_1_790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_97 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p)

private theorem ec7940_1180_1_791 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_778 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_778 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1180_1_778

private theorem ec7940_1180_1_793 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_774 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_774 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec7940_1180_1_774

private theorem ec7940_1180_1_794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_97 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p)

private theorem ec7940_1180_1_795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000008) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p)

private theorem ec7940_1180_1_798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p) ec7940_1180_1_108 (ec7940_1180_1_730 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p)

private theorem ec7940_1180_1_799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_792 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_792 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_792 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_792 p)

private theorem ec7940_1180_1_801 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_108 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p)

private theorem ec7940_1180_1_803 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_792 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_792 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_792 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_792 p)

private theorem ec7940_1180_1_804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_108 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p)

private theorem ec7940_1180_1_807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p)

private theorem ec7940_1180_1_809 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_808 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_808 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_808 p)

private theorem ec7940_1180_1_820 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_766 p) ec7940_1180_1_131 (ec7940_1180_1_766 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_193 (ec7940_1180_1_766 p)

private theorem ec7940_1180_1_822 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_766 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_252 (ec7940_1180_1_766 p)

private theorem ec7940_1180_1_823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7551024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7551024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7551024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_106 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p)

private theorem ec7940_1180_1_824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7551024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7551024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7551024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p)

private theorem ec7940_1180_1_827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p) ec7940_1180_1_106 (ec7940_1180_1_764 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p)

private theorem ec7940_1180_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7551024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7551024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7551024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_106 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p)

private theorem ec7940_1180_1_830 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_766 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_131 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_230 (ec7940_1180_1_766 p)

private theorem ec7940_1180_1_831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_766 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_131 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_233 (ec7940_1180_1_766 p)

private theorem ec7940_1180_1_832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_821 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_821 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_821 p)

private theorem ec7940_1180_1_833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_826 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_826 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_826 p)

private theorem ec7940_1180_1_834 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_826 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_826 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_826 p)

private theorem ec7940_1180_1_835 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_826 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_826 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_826 p)

private theorem ec7940_1180_1_836 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_821 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_821 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_821 p)

private theorem ec7940_1180_1_843 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_815 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_815 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_54 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_113 (ec7940_1180_1_815 p)

private theorem ec7940_1180_1_844 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_815 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_815 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_54 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_134 (ec7940_1180_1_815 p)

private theorem ec7940_1180_1_846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_815 p) ec7940_1180_1_54 (ec7940_1180_1_815 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_132 (ec7940_1180_1_815 p)

private theorem ec7940_1180_1_850 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462231962624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462231962624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462231962624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_104 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p)

private theorem ec7940_1180_1_851 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p) ec7940_1180_1_104 (ec7940_1180_1_816 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p)

private theorem ec7940_1180_1_852 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462231962624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462231962624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462231962624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_104 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p)

private theorem ec7940_1180_1_853 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462231962624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462231962624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462231962624) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p)

private theorem ec7940_1180_1_855 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_86) ec7940_1180_1_308 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec7940_1180_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1180_1_86)) (Nat.mul n ec7940_1180_1_308) :=
  ec7940_1180_1_763 ec7940_1180_1_86 ec7940_1180_1_308

private theorem ec7940_1180_1_857 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_849 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_849 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_849 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_849 p)

private theorem ec7940_1180_1_859 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_849 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_849 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_849 p)

private theorem ec7940_1180_1_860 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_849 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_849 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_849 p)

private theorem ec7940_1180_1_861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_849 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_849 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_849 p)

private theorem ec7940_1180_1_866 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_582 p) (ec7940_1180_1_549 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1180_1_549 p) (ec7940_1180_1_582 p) (ec7940_1180_1_447 p)

private theorem ec7940_1180_1_867 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_105 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p)

private theorem ec7940_1180_1_868 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p) ec7940_1180_1_105 (ec7940_1180_1_848 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p)

private theorem ec7940_1180_1_869 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451529472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451529472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_199 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p)

private theorem ec7940_1180_1_870 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_105 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p)

private theorem ec7940_1180_1_871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451529472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451529472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p)

private theorem ec7940_1180_1_872 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p) ec7940_1180_1_199 (ec7940_1180_1_840 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p)

private theorem ec7940_1180_1_875 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451529472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451529472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_199 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p)

private theorem ec7940_1180_1_876 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p)

private theorem ec7940_1180_1_877 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_873 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_873 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_873 p)

private theorem ec7940_1180_1_878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_873 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_873 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_873 p)

private theorem ec7940_1180_1_880 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_873 p)

private theorem ec7940_1180_1_882 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_873 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_873 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_873 p)

private theorem ec7940_1180_1_883 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_873 p)

private theorem ec7940_1180_1_884 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_874 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_874 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_874 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_874 p)

private theorem ec7940_1180_1_885 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_874 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_874 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_874 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_874 p)

private theorem ec7940_1180_1_887 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_254 (ec7940_1180_1_858 p)

private theorem ec7940_1180_1_888 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_862 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_862 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_212 (ec7940_1180_1_862 p)

private theorem ec7940_1180_1_889 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_125 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_248 (ec7940_1180_1_858 p)

private theorem ec7940_1180_1_890 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_854 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_854 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_252 (ec7940_1180_1_854 p)

private theorem ec7940_1180_1_892 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_125 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_215 (ec7940_1180_1_858 p)

private theorem ec7940_1180_1_893 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_854 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_854 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_131 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_230 (ec7940_1180_1_854 p)

private theorem ec7940_1180_1_894 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_862 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_862 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_114 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_253 (ec7940_1180_1_862 p)

private theorem ec7940_1180_1_895 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_854 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_854 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_131 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_233 (ec7940_1180_1_854 p)

private theorem ec7940_1180_1_896 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_862 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_862 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_114 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_241 (ec7940_1180_1_862 p)

private theorem ec7940_1180_1_897 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_854 p) ec7940_1180_1_131 (ec7940_1180_1_854 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_193 (ec7940_1180_1_854 p)

private theorem ec7940_1180_1_898 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p) ec7940_1180_1_125 (ec7940_1180_1_858 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_250 (ec7940_1180_1_858 p)

private theorem ec7940_1180_1_899 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_862 p) ec7940_1180_1_114 (ec7940_1180_1_862 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_257 (ec7940_1180_1_862 p)

private theorem ec7940_1180_1_901 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1180_1_741 p) (ec7940_1180_1_540 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec7940_1180_1_540 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_741 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec7940_1180_1_741 p) (ec7940_1180_1_540 p)).2.2.1

private theorem ec7940_1180_1_902 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_891 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_891 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_891 p)

private theorem ec7940_1180_1_905 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_886 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1180_1_886 p)

private theorem ec7940_1180_1_907 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_891 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_891 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_891 p)

private theorem ec7940_1180_1_910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_886 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_886 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_886 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_886 p)

private theorem ec7940_1180_1_912 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495 ec7940_1180_1_4 ec7940_1180_1_294 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495 ec7940_1180_1_4 ec7940_1180_1_152 ec7940_1180_1_294 ec7940_1180_1_573

private theorem ec7940_1180_1_913 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 ec7940_1180_1_490 ec7940_1180_1_29 ec7940_1180_1_322 :=
  ec7940_1180_1_98 ec7940_1180_1_490 ec7940_1180_1_29 ec7940_1180_1_136 ec7940_1180_1_322 ec7940_1180_1_581

private theorem ec7940_1180_1_914 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7204548628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7204548628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7204548628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_133 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p)

private theorem ec7940_1180_1_915 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7204548628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7204548628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7204548628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p)

private theorem ec7940_1180_1_916 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p) ec7940_1180_1_133 (ec7940_1180_1_864 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p)

private theorem ec7940_1180_1_918 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7204548628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7204548628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7204548628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_133 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p)

private theorem ec7940_1180_1_922 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_919 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_919 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_919 p)

private theorem ec7940_1180_1_927 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_849 p) ec7940_1180_1_86 ec7940_1180_1_243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_849 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1180_1_86) (Nat.mul n ec7940_1180_1_243) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_860 p ec7940_1180_1_86 ec7940_1180_1_243

private theorem ec7940_1180_1_929 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_565 p) → @LE.le Real Real.instLE (ec7940_1180_1_749 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_565 p) (ec7940_1180_1_749 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1180_1_565 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_749 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_565 p) (ec7940_1180_1_749 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_1180_1_565 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_1180_1_749 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_565 p) (ec7940_1180_1_749 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_565 p) → @LE.le Real Real.instLE (ec7940_1180_1_565 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_565 p) (ec7940_1180_1_749 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_1180_1_749 p) → @LE.le Real Real.instLE (ec7940_1180_1_749 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_565 p) (ec7940_1180_1_749 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_565 p) (ec7940_1180_1_749 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_565 p) (ec7940_1180_1_749 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_565 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_749 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_565 p) (ec7940_1180_1_749 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_1180_1_565 p) (ec7940_1180_1_749 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_565 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_749 p))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1180_1_565 p) (ec7940_1180_1_749 p)).2.2.2.2.2

private theorem ec7940_1180_1_947 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_873 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_86) ec7940_1180_1_321 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_873 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1180_1_86)) (Nat.mul n ec7940_1180_1_321) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_877 p ec7940_1180_1_86 ec7940_1180_1_321

private theorem ec7940_1180_1_956 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_109 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p)

private theorem ec7940_1180_1_957 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097228) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p)

private theorem ec7940_1180_1_959 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p) ec7940_1180_1_109 (ec7940_1180_1_941 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p)

private theorem ec7940_1180_1_961 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_109 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p)

private theorem ec7940_1180_1_964 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_958 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_958 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_958 p)

private theorem ec7940_1180_1_970 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570 ec7940_1180_1_58 ec7940_1180_1_456 :=
  ec7940_1180_1_651 ec7940_1180_1_58 ec7940_1180_1_40 ec7940_1180_1_456 ec7940_1180_1_656

private theorem ec7940_1180_1_986 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_635 p) ec7940_1180_1_29 (ec7940_1180_1_309 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_98 (ec7940_1180_1_635 p) ec7940_1180_1_29 (ec7940_1180_1_460 p) (ec7940_1180_1_309 p) (ec7940_1180_1_681 p)

private theorem ec7940_1180_1_988 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_980 p) ec7940_1180_1_114 (ec7940_1180_1_980 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_257 (ec7940_1180_1_980 p)

private theorem ec7940_1180_1_990 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_980 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_980 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_212 (ec7940_1180_1_980 p)

private theorem ec7940_1180_1_991 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_980 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_980 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_114 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_253 (ec7940_1180_1_980 p)

private theorem ec7940_1180_1_992 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_980 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_980 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_114 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_241 (ec7940_1180_1_980 p)

private theorem ec7940_1180_1_993 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p) ec7940_1180_1_125 (ec7940_1180_1_981 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_250 (ec7940_1180_1_981 p)

private theorem ec7940_1180_1_995 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_125 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_215 (ec7940_1180_1_981 p)

private theorem ec7940_1180_1_996 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_254 (ec7940_1180_1_981 p)

private theorem ec7940_1180_1_997 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_125 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_248 (ec7940_1180_1_981 p)

private theorem ec7940_1180_1_998 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 ec7940_1180_1_631 ec7940_1180_1_68 ec7940_1180_1_454 :=
  ec7940_1180_1_698 ec7940_1180_1_68 ec7940_1180_1_262 ec7940_1180_1_454 ec7940_1180_1_693

private theorem ec7940_1180_1_999 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_994 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1180_1_994 p)

private theorem ec7940_1180_1_1000 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_994 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_994 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_994 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_994 p)

private theorem ec7940_1180_1_1004 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_643 p) ec7940_1180_1_68 (ec7940_1180_1_491 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_714 p ec7940_1180_1_68 (ec7940_1180_1_159 p) (ec7940_1180_1_491 p) (ec7940_1180_1_712 p)

private theorem ec7940_1180_1_1009 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_659 p) ec7940_1180_1_68 ec7940_1180_1_527 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_729 p ec7940_1180_1_68 (ec7940_1180_1_159 p) ec7940_1180_1_527 (ec7940_1180_1_727 p)

private theorem ec7940_1180_1_1016 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682 ec7940_1180_1_117 ec7940_1180_1_568 :=
  ec7940_1180_1_755 ec7940_1180_1_117 ec7940_1180_1_43 ec7940_1180_1_568 ec7940_1180_1_754

private theorem ec7940_1180_1_1022 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709 ec7940_1180_1_65 ec7940_1180_1_629 :=
  ec7940_1180_1_782 ec7940_1180_1_65 ec7940_1180_1_39 ec7940_1180_1_629 ec7940_1180_1_779

private theorem ec7940_1180_1_1023 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707 ec7940_1180_1_52 ec7940_1180_1_633 :=
  ec7940_1180_1_783 ec7940_1180_1_52 ec7940_1180_1_40 ec7940_1180_1_633 ec7940_1180_1_780

private theorem ec7940_1180_1_1025 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p) ec7940_1180_1_53 (ec7940_1180_1_601 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_795 p ec7940_1180_1_53 ec7940_1180_1_136 (ec7940_1180_1_601 p) (ec7940_1180_1_787 p)

private theorem ec7940_1180_1_1027 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p) ec7940_1180_1_66 (ec7940_1180_1_625 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_807 p ec7940_1180_1_66 (ec7940_1180_1_87 p) (ec7940_1180_1_625 p) (ec7940_1180_1_798 p)

private theorem ec7940_1180_1_1028 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570 ec7940_1180_1_19 ec7940_1180_1_306 :=
  ec7940_1180_1_651 ec7940_1180_1_19 ec7940_1180_1_43 ec7940_1180_1_306 ec7940_1180_1_970

private theorem ec7940_1180_1_1038 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p) ec7940_1180_1_70 (ec7940_1180_1_657 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_824 p ec7940_1180_1_70 (ec7940_1180_1_175 p) (ec7940_1180_1_657 p) (ec7940_1180_1_827 p)

private theorem ec7940_1180_1_1039 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_766 p) ec7940_1180_1_59 (ec7940_1180_1_497 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_822 p ec7940_1180_1_59 (ec7940_1180_1_524 p) (ec7940_1180_1_497 p) (ec7940_1180_1_820 p)

private theorem ec7940_1180_1_1043 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 ec7940_1180_1_631 ec7940_1180_1_22 ec7940_1180_1_312 :=
  ec7940_1180_1_698 ec7940_1180_1_22 ec7940_1180_1_42 ec7940_1180_1_312 ec7940_1180_1_998

private theorem ec7940_1180_1_1047 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_815 p) ec7940_1180_1_29 (ec7940_1180_1_645 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_98 (ec7940_1180_1_815 p) ec7940_1180_1_29 (ec7940_1180_1_451 p) (ec7940_1180_1_645 p) (ec7940_1180_1_846 p)

private theorem ec7940_1180_1_1049 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_643 p) ec7940_1180_1_22 ec7940_1180_1_312 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_714 p ec7940_1180_1_22 (ec7940_1180_1_175 p) ec7940_1180_1_312 (ec7940_1180_1_1004 p)

private theorem ec7940_1180_1_1050 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p) ec7940_1180_1_51 (ec7940_1180_1_623 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_853 p ec7940_1180_1_51 (ec7940_1180_1_451 p) (ec7940_1180_1_623 p) (ec7940_1180_1_851 p)

private theorem ec7940_1180_1_1051 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec7940_1180_1_102 (ec7940_1180_1_659 p) ec7940_1180_1_22 ec7940_1180_1_312 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_729 p ec7940_1180_1_22 ec7940_1180_1_262 ec7940_1180_1_312 (ec7940_1180_1_1009 p)

private theorem ec7940_1180_1_1055 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p) ec7940_1180_1_111 (ec7940_1180_1_742 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_871 p ec7940_1180_1_111 (ec7940_1180_1_150 p) (ec7940_1180_1_742 p) (ec7940_1180_1_872 p)

private theorem ec7940_1180_1_1056 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p) ec7940_1180_1_71 (ec7940_1180_1_768 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_876 p ec7940_1180_1_71 ec7940_1180_1_139 (ec7940_1180_1_768 p) (ec7940_1180_1_868 p)

private theorem ec7940_1180_1_1058 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_602 p) (ec7940_1180_1_470 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_126 p (ec7940_1180_1_460 p) (ec7940_1180_1_183 p) (ec7940_1180_1_602 p) (ec7940_1180_1_470 p) (ec7940_1180_1_608 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec7940_1180_1_87 p) (nat_lit 4) (ec7940_1180_1_84 p) (ec7940_1180_1_451 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_1180_1_451 p))) (ec7940_1180_1_753 p)

private theorem ec7940_1180_1_1059 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_862 p) ec7940_1180_1_69 (ec7940_1180_1_614 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_888 p ec7940_1180_1_69 (ec7940_1180_1_565 p) (ec7940_1180_1_614 p) (ec7940_1180_1_899 p)

private theorem ec7940_1180_1_1060 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_854 p) ec7940_1180_1_59 (ec7940_1180_1_661 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_890 p ec7940_1180_1_59 (ec7940_1180_1_524 p) (ec7940_1180_1_661 p) (ec7940_1180_1_897 p)

private theorem ec7940_1180_1_1061 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p) ec7940_1180_1_56 (ec7940_1180_1_615 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_887 p ec7940_1180_1_56 (ec7940_1180_1_565 p) (ec7940_1180_1_615 p) (ec7940_1180_1_898 p)

private theorem ec7940_1180_1_1062 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682 ec7940_1180_1_62 ec7940_1180_1_457 :=
  ec7940_1180_1_755 ec7940_1180_1_62 ec7940_1180_1_39 ec7940_1180_1_457 ec7940_1180_1_1016

private theorem ec7940_1180_1_1064 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p) ec7940_1180_1_61 (ec7940_1180_1_726 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_915 p ec7940_1180_1_61 (ec7940_1180_1_451 p) (ec7940_1180_1_726 p) (ec7940_1180_1_916 p)

private theorem ec7940_1180_1_1067 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709 ec7940_1180_1_18 ec7940_1180_1_313 :=
  ec7940_1180_1_782 ec7940_1180_1_18 ec7940_1180_1_469 ec7940_1180_1_313 ec7940_1180_1_1022

private theorem ec7940_1180_1_1068 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707 ec7940_1180_1_20 ec7940_1180_1_296 :=
  ec7940_1180_1_783 ec7940_1180_1_20 ec7940_1180_1_469 ec7940_1180_1_296 ec7940_1180_1_1023

private theorem ec7940_1180_1_1069 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p)) ec7940_1180_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_97 ec7940_1180_1_33) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_790 p ec7940_1180_1_33 ec7940_1180_1_86 (ec7940_1180_1_479 p) (ec7940_1180_1_1025 p)

private theorem ec7940_1180_1_1070 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p) ec7940_1180_1_33 (ec7940_1180_1_479 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_795 p ec7940_1180_1_33 ec7940_1180_1_86 (ec7940_1180_1_479 p) (ec7940_1180_1_1025 p)

private theorem ec7940_1180_1_1073 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p) ec7940_1180_1_2 ec7940_1180_1_316 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_807 p ec7940_1180_1_2 (ec7940_1180_1_461 p) ec7940_1180_1_316 (ec7940_1180_1_1027 p)

private theorem ec7940_1180_1_1075 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_950 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_933 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1180_1_950 p) (ec7940_1180_1_933 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec7940_1180_1_717 p) (ec7940_1180_1_540 p))

private theorem ec7940_1180_1_1076 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_766 p) ec7940_1180_1_9 ec7940_1180_1_293 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_822 p ec7940_1180_1_9 (ec7940_1180_1_150 p) ec7940_1180_1_293 (ec7940_1180_1_1039 p)

private theorem ec7940_1180_1_1078 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p) ec7940_1180_1_6 ec7940_1180_1_267 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_824 p ec7940_1180_1_6 (ec7940_1180_1_515 p) ec7940_1180_1_267 (ec7940_1180_1_1038 p)

private theorem ec7940_1180_1_1080 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p) ec7940_1180_1_47 (ec7940_1180_1_805 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_957 p ec7940_1180_1_47 (ec7940_1180_1_549 p) (ec7940_1180_1_805 p) (ec7940_1180_1_959 p)

private theorem ec7940_1180_1_1083 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682 ec7940_1180_1_30 ec7940_1180_1_310 :=
  ec7940_1180_1_755 ec7940_1180_1_30 ec7940_1180_1_42 ec7940_1180_1_310 ec7940_1180_1_1062

private theorem ec7940_1180_1_1084 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p) ec7940_1180_1_5 ec7940_1180_1_284 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_853 p ec7940_1180_1_5 (ec7940_1180_1_463 p) ec7940_1180_1_284 (ec7940_1180_1_1050 p)

private theorem ec7940_1180_1_1089 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_862 p) ec7940_1180_1_32 (ec7940_1180_1_486 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_888 p ec7940_1180_1_32 ec7940_1180_1_136 (ec7940_1180_1_486 p) (ec7940_1180_1_1059 p)

private theorem ec7940_1180_1_1090 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p) ec7940_1180_1_13 (ec7940_1180_1_473 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_887 p ec7940_1180_1_13 ec7940_1180_1_136 (ec7940_1180_1_473 p) (ec7940_1180_1_1061 p)

private theorem ec7940_1180_1_1091 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1760012) ec7940_1180_1_131 (ec7940_1180_1_854 p) ec7940_1180_1_9 ec7940_1180_1_293 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_890 p ec7940_1180_1_9 (ec7940_1180_1_515 p) ec7940_1180_1_293 (ec7940_1180_1_1060 p)

private theorem ec7940_1180_1_1092 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p) ec7940_1180_1_76 (ec7940_1180_1_492 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_871 p ec7940_1180_1_76 (ec7940_1180_1_463 p) (ec7940_1180_1_492 p) (ec7940_1180_1_1055 p)

private theorem ec7940_1180_1_1093 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p) ec7940_1180_1_12 ec7940_1180_1_278 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_876 p ec7940_1180_1_12 (ec7940_1180_1_652 p) ec7940_1180_1_278 (ec7940_1180_1_1056 p)

private theorem ec7940_1180_1_1094 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p) ec7940_1180_1_56 (ec7940_1180_1_954 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_996 p ec7940_1180_1_56 ec7940_1180_1_139 (ec7940_1180_1_954 p) (ec7940_1180_1_993 p)

private theorem ec7940_1180_1_1095 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_980 p) ec7940_1180_1_69 (ec7940_1180_1_953 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_990 p ec7940_1180_1_69 ec7940_1180_1_139 (ec7940_1180_1_953 p) (ec7940_1180_1_988 p)

private theorem ec7940_1180_1_1097 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_232 (nat_lit 1)) :=
  ec7940_1180_1_752 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec7940_1180_1_1083

private theorem ec7940_1180_1_1098 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p) ec7940_1180_1_16 ec7940_1180_1_289 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_915 p ec7940_1180_1_16 (ec7940_1180_1_602 p) ec7940_1180_1_289 (ec7940_1180_1_1064 p)

private theorem ec7940_1180_1_1101 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_331 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p)

private theorem ec7940_1180_1_1102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) ec7940_1180_1_331 (ec7940_1180_1_1096 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p)

private theorem ec7940_1180_1_1103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_331 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p)

private theorem ec7940_1180_1_1104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p)

private theorem ec7940_1180_1_1105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1100 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1100 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1100 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_1100 p)

private theorem ec7940_1180_1_1106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1100 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1100 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1100 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1180_1_1100 p)

private theorem ec7940_1180_1_1109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p)) ec7940_1180_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_104 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_850 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 462231962624)) (ec7940_1180_1_1084 p)

private theorem ec7940_1180_1_1113 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p)) ec7940_1180_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_105 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_867 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14409097224)) (ec7940_1180_1_1093 p)

private theorem ec7940_1180_1_1114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_858 p)) (ec7940_1180_1_437 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_125 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_892 p (nat_lit 1) (ec7940_1180_1_437 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec7940_1180_1_1090 p)

private theorem ec7940_1180_1_1116 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p) ec7940_1180_1_17 ec7940_1180_1_280 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_957 p ec7940_1180_1_17 (ec7940_1180_1_676 p) ec7940_1180_1_280 (ec7940_1180_1_1080 p)

private theorem ec7940_1180_1_1117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p) ec7940_1180_1_23 ec7940_1180_1_311 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_871 p ec7940_1180_1_23 (ec7940_1180_1_175 p) ec7940_1180_1_311 (ec7940_1180_1_1092 p)

private theorem ec7940_1180_1_1124 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_199 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_875 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 451529472)) (ec7940_1180_1_1117 p)

private theorem ec7940_1180_1_1128 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p) ec7940_1180_1_13 (ec7940_1180_1_772 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_996 p ec7940_1180_1_13 (ec7940_1180_1_652 p) (ec7940_1180_1_772 p) (ec7940_1180_1_1094 p)

private theorem ec7940_1180_1_1129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec7940_1180_1_114 (ec7940_1180_1_980 p) ec7940_1180_1_32 (ec7940_1180_1_770 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_990 p ec7940_1180_1_32 (ec7940_1180_1_652 p) (ec7940_1180_1_770 p) (ec7940_1180_1_1095 p)

private theorem ec7940_1180_1_1130 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125 (ec7940_1180_1_981 p)) (ec7940_1180_1_652 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_125 ec7940_1180_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_995 p ec7940_1180_1_13 (ec7940_1180_1_652 p) (ec7940_1180_1_772 p) (ec7940_1180_1_1094 p)

private theorem ec7940_1180_1_1132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)

private theorem ec7940_1180_1_1133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_583 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)

private theorem ec7940_1180_1_1134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_583 (ec7940_1180_1_1125 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)

private theorem ec7940_1180_1_1135 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_583 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)

private theorem ec7940_1180_1_1136 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_1131 p)

private theorem ec7940_1180_1_1137 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_1131 p)

private theorem ec7940_1180_1_1138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_1131 p)

private theorem ec7940_1180_1_1139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_1131 p)

private theorem ec7940_1180_1_1140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1180_1_1131 p)

private theorem ec7940_1180_1_1141 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_1131 p)

private theorem ec7940_1180_1_1142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_1131 p)

private theorem ec7940_1180_1_1143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1180_1_1131 p)

private theorem ec7940_1180_1_1144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_1131 p)

private theorem ec7940_1180_1_1145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (ec7940_1180_1_175 p) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_175 p) y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1143 p (ec7940_1180_1_175 p)

private theorem ec7940_1180_1_1146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) ec7940_1180_1_469 ec7940_1180_1_613 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1180_1_469) (Nat.mul n ec7940_1180_1_613) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1141 p ec7940_1180_1_469 ec7940_1180_1_613

private theorem ec7940_1180_1_1148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)

private theorem ec7940_1180_1_1149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_611 (ec7940_1180_1_1147 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)

private theorem ec7940_1180_1_1150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)

private theorem ec7940_1180_1_1152 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)

private theorem ec7940_1180_1_1153 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_1151 p)

private theorem ec7940_1180_1_1154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1180_1_1151 p)

private theorem ec7940_1180_1_1155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1180_1_1151 p)

private theorem ec7940_1180_1_1156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_1151 p)

private theorem ec7940_1180_1_1157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_1151 p)

private theorem ec7940_1180_1_1158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_1151 p)

private theorem ec7940_1180_1_1159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_1151 p)

private theorem ec7940_1180_1_1160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_1151 p)

private theorem ec7940_1180_1_1162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) ec7940_1180_1_86 ec7940_1180_1_626 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec7940_1180_1_86) (Nat.mul n ec7940_1180_1_626) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1158 p ec7940_1180_1_86 ec7940_1180_1_626

private theorem ec7940_1180_1_1163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_582 p) (ec7940_1180_1_602 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_126 p (ec7940_1180_1_438 p) (ec7940_1180_1_460 p) (ec7940_1180_1_582 p) (ec7940_1180_1_602 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_1180_1_354 p (ec7940_1180_1_438 p)) (ec7940_1180_1_582 p) (ec7940_1180_1_685 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1180_1_87 p) (ec7940_1180_1_438 p) (ec7940_1180_1_440 p) (ec7940_1180_1_571 p) (ec7940_1180_1_685 p) (ec7940_1180_1_119 p) (ec7940_1180_1_453 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_1180_1_87 p) ec7940_1180_1_86 (ec7940_1180_1_571 p) (ec7940_1180_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_1180_1_571 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_1180_1_438 p) (ec7940_1180_1_87 p) (ec7940_1180_1_571 p) (ec7940_1180_1_440 p) (ec7940_1180_1_685 p) (ec7940_1180_1_453 p) (ec7940_1180_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec7940_1180_1_87 p) (ec7940_1180_1_571 p) ec7940_1180_1_86 (ec7940_1180_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec7940_1180_1_571 p))))) (ec7940_1180_1_608 p) (ec7940_1180_1_190 p)

private theorem ec7940_1180_1_1166 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_152 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495 (Nat.add ec7940_1180_1_337 ec7940_1180_1_448) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_152 (nat_lit 0) (ec7940_1180_1_81 ec7940_1180_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1180_1_579) (ec7940_1180_1_572 ec7940_1180_1_4 ec7940_1180_1_152 ec7940_1180_1_294 ec7940_1180_1_573) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1180_1_579 ec7940_1180_1_337 ec7940_1180_1_448 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1180_1_579 ec7940_1180_1_225 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1180_1_579 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_86 (nat_lit 0) ec7940_1180_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1180_1_579) (ec7940_1180_1_577 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1180_1_912) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1180_1_579 ec7940_1180_1_178 ec7940_1180_1_152 ec7940_1180_1_227 ec7940_1180_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1180_1_579 ec7940_1180_1_86 ec7940_1180_1_123 (nat_lit 1000000) (ec7940_1180_1_572 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_1180_1_912)) (ec7940_1180_1_577 ec7940_1180_1_4 ec7940_1180_1_152 ec7940_1180_1_294 ec7940_1180_1_573) ec7940_1180_1_494))

private theorem ec7940_1180_1_1167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_89 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_152 (ec7940_1180_1_89 p) ec7940_1180_1_1166 (ec7940_1180_1_388 p)

private theorem ec7940_1180_1_1168 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1180_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_89 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec7940_1180_1_152 (ec7940_1180_1_89 p) (ec7940_1180_1_388 p) ec7940_1180_1_1166

private theorem ec7940_1180_1_1169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_89 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1180_1_89 p) (ec7940_1180_1_87 p) (ec7940_1180_1_333 p) (ec7940_1180_1_1167 p)

private theorem ec7940_1180_1_1170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_87 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_89 p) (ec7940_1180_1_87 p) (ec7940_1180_1_1167 p) (ec7940_1180_1_333 p)

private theorem ec7940_1180_1_1171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_478 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_484 p) (ec7940_1180_1_478 p) ((ec7940_1180_1_427 p).1 (ec7940_1180_1_1170 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1180_1_478 p) (ec7940_1180_1_484 p) (ec7940_1180_1_200 p))

private theorem ec7940_1180_1_1173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_84 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_478 p) (ec7940_1180_1_84 p) (ec7940_1180_1_1171 p) (ec7940_1180_1_556 p)

private theorem ec7940_1180_1_1174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) ec7940_1180_1_191 (ec7940_1180_1_1074 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1104 p ec7940_1180_1_191 (ec7940_1180_1_936 p) (ec7940_1180_1_1074 p) (ec7940_1180_1_1102 p)

private theorem ec7940_1180_1_1176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) ec7940_1180_1_118 (ec7940_1180_1_1029 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1104 p ec7940_1180_1_118 (ec7940_1180_1_937 p) (ec7940_1180_1_1029 p) (ec7940_1180_1_1174 p)

private theorem ec7940_1180_1_1177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_559 (ec7940_1180_1_1120 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_559 (ec7940_1180_1_767 p) (ec7940_1180_1_1120 p) (ec7940_1180_1_1134 p)

private theorem ec7940_1180_1_1178 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_598 (ec7940_1180_1_1126 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_598 (ec7940_1180_1_749 p) (ec7940_1180_1_1126 p) (ec7940_1180_1_1149 p)

private theorem ec7940_1180_1_1179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_460 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_112 (ec7940_1180_1_635 p) ec7940_1180_1_589 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_460 p) (nat_lit 0) ec7940_1180_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_1180_1_683 p)) (ec7940_1180_1_684 p ec7940_1180_1_29 (ec7940_1180_1_460 p) (ec7940_1180_1_309 p) (ec7940_1180_1_681 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_683 p) ec7940_1180_1_341 ec7940_1180_1_443 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_683 p) ec7940_1180_1_214 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_683 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_84 p) (nat_lit 0) ec7940_1180_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1180_1_683 p)) (ec7940_1180_1_686 p (nat_lit 1) (ec7940_1180_1_84 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1180_1_986 p)) (ec7940_1180_1_1173 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_683 p) (ec7940_1180_1_183 p) (ec7940_1180_1_460 p) ec7940_1180_1_242 ec7940_1180_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_683 p) (ec7940_1180_1_84 p) ec7940_1180_1_115 (nat_lit 4) (ec7940_1180_1_684 p (nat_lit 1) (ec7940_1180_1_84 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1180_1_986 p))) (ec7940_1180_1_686 p ec7940_1180_1_29 (ec7940_1180_1_460 p) (ec7940_1180_1_309 p) (ec7940_1180_1_681 p)) (ec7940_1180_1_753 p)))

private theorem ec7940_1180_1_1180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) ec7940_1180_1_54 (ec7940_1180_1_1007 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1104 p ec7940_1180_1_54 (ec7940_1180_1_472 p) (ec7940_1180_1_1007 p) (ec7940_1180_1_1176 p)

private theorem ec7940_1180_1_1181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) ec7940_1180_1_29 (ec7940_1180_1_967 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1104 p ec7940_1180_1_29 (ec7940_1180_1_526 p) (ec7940_1180_1_967 p) (ec7940_1180_1_1180 p)

private theorem ec7940_1180_1_1182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_538 (ec7940_1180_1_1111 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_538 (ec7940_1180_1_591 p) (ec7940_1180_1_1111 p) (ec7940_1180_1_1177 p)

private theorem ec7940_1180_1_1183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) ec7940_1180_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_576) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_576 ec7940_1180_1_39 (ec7940_1180_1_1123 p) (ec7940_1180_1_1178 p)

private theorem ec7940_1180_1_1184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_576 (ec7940_1180_1_1123 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_576 ec7940_1180_1_39 (ec7940_1180_1_1123 p) (ec7940_1180_1_1178 p)

private theorem ec7940_1180_1_1185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_509 (ec7940_1180_1_1082 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_509 (ec7940_1180_1_938 p) (ec7940_1180_1_1082 p) (ec7940_1180_1_1182 p)

private theorem ec7940_1180_1_1186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_557 (ec7940_1180_1_1122 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_557 ec7940_1180_1_41 (ec7940_1180_1_1122 p) (ec7940_1180_1_1184 p)

private theorem ec7940_1180_1_1187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_475 (ec7940_1180_1_1077 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_475 (ec7940_1180_1_159 p) (ec7940_1180_1_1077 p) (ec7940_1180_1_1185 p)

private theorem ec7940_1180_1_1188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_465 (ec7940_1180_1_1063 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_465 ec7940_1180_1_262 (ec7940_1180_1_1063 p) (ec7940_1180_1_1187 p)

private theorem ec7940_1180_1_1189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_541 (ec7940_1180_1_1118 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_541 (ec7940_1180_1_150 p) (ec7940_1180_1_1118 p) (ec7940_1180_1_1186 p)

private theorem ec7940_1180_1_1190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_446 (ec7940_1180_1_1052 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_446 ec7940_1180_1_39 (ec7940_1180_1_1052 p) (ec7940_1180_1_1188 p)

private theorem ec7940_1180_1_1191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) ec7940_1180_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_583 ec7940_1180_1_446) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1133 p ec7940_1180_1_446 ec7940_1180_1_39 (ec7940_1180_1_1052 p) (ec7940_1180_1_1188 p)

private theorem ec7940_1180_1_1192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_525 (ec7940_1180_1_1112 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_525 (ec7940_1180_1_175 p) (ec7940_1180_1_1112 p) (ec7940_1180_1_1189 p)

private theorem ec7940_1180_1_1193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_436 (ec7940_1180_1_1030 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_436 (ec7940_1180_1_488 p) (ec7940_1180_1_1030 p) (ec7940_1180_1_1190 p)

private theorem ec7940_1180_1_1194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_481 (ec7940_1180_1_1107 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_481 (ec7940_1180_1_474 p) (ec7940_1180_1_1107 p) (ec7940_1180_1_1192 p)

private theorem ec7940_1180_1_1195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_400 (ec7940_1180_1_1003 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_400 (ec7940_1180_1_512 p) (ec7940_1180_1_1003 p) (ec7940_1180_1_1193 p)

private theorem ec7940_1180_1_1196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_357 (ec7940_1180_1_972 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_357 (ec7940_1180_1_175 p) (ec7940_1180_1_972 p) (ec7940_1180_1_1195 p)

private theorem ec7940_1180_1_1197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) (ec7940_1180_1_175 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_583 ec7940_1180_1_357) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1133 p ec7940_1180_1_357 (ec7940_1180_1_175 p) (ec7940_1180_1_972 p) (ec7940_1180_1_1195 p)

private theorem ec7940_1180_1_1198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_468 (ec7940_1180_1_1088 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_468 (ec7940_1180_1_620 p) (ec7940_1180_1_1088 p) (ec7940_1180_1_1194 p)

private theorem ec7940_1180_1_1199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_292 ec7940_1180_1_863 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_292 (ec7940_1180_1_458 p) ec7940_1180_1_863 (ec7940_1180_1_1196 p)

private theorem ec7940_1180_1_1200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_757 (Nat.add ec7940_1180_1_600 ec7940_1180_1_930) (Bool.or Bool.true Bool.true) :=
  ec7940_1180_1_761 ec7940_1180_1_600 ec7940_1180_1_930 Bool.true Bool.true (ec7940_1180_1_769 ec7940_1180_1_578 Bool.true (nat_lit 38399) (ec7940_1180_1_762 ec7940_1180_1_185 ec7940_1180_1_79 ec7940_1180_1_364 ec7940_1180_1_430 (ec7940_1180_1_855 (nat_lit 69) ec7940_1180_1_1097) (ec7940_1180_1_765 ec7940_1180_1_39 ec7940_1180_1_416 (nat_lit 100) (ec7940_1180_1_756 ec7940_1180_1_62 ec7940_1180_1_39 ec7940_1180_1_457 ec7940_1180_1_1016)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709 (Nat.add ec7940_1180_1_516 ec7940_1180_1_554) ec7940_1180_1_185 ec7940_1180_1_79 (Nat.mul (nat_lit 69) ec7940_1180_1_246) (Nat.mul (nat_lit 100) ec7940_1180_1_375) (ec7940_1180_1_789 ec7940_1180_1_86 ec7940_1180_1_246 (nat_lit 69) (ec7940_1180_1_771 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec7940_1180_1_1067)) (ec7940_1180_1_791 ec7940_1180_1_39 ec7940_1180_1_375 (nat_lit 100) (ec7940_1180_1_785 ec7940_1180_1_65 ec7940_1180_1_39 ec7940_1180_1_629 ec7940_1180_1_779)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1180_1_778 ec7940_1180_1_516 ec7940_1180_1_554 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1180_1_778 ec7940_1180_1_185 ec7940_1180_1_476 ec7940_1180_1_318 ec7940_1180_1_361 (ec7940_1180_1_791 ec7940_1180_1_86 ec7940_1180_1_195 (nat_lit 69) (ec7940_1180_1_785 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec7940_1180_1_1067)) (ec7940_1180_1_789 ec7940_1180_1_469 ec7940_1180_1_290 (nat_lit 100) (ec7940_1180_1_771 ec7940_1180_1_18 ec7940_1180_1_469 ec7940_1180_1_313 ec7940_1180_1_1022)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1180_1_778 ec7940_1180_1_502 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1180_1_778 ec7940_1180_1_469 ec7940_1180_1_39 ec7940_1180_1_300 ec7940_1180_1_366 (ec7940_1180_1_785 ec7940_1180_1_18 ec7940_1180_1_469 ec7940_1180_1_313 ec7940_1180_1_1022) (ec7940_1180_1_771 ec7940_1180_1_65 ec7940_1180_1_39 ec7940_1180_1_629 ec7940_1180_1_779) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec7940_1180_1_761 ec7940_1180_1_617 ec7940_1180_1_743 Bool.true Bool.false (ec7940_1180_1_769 ec7940_1180_1_593 Bool.true (nat_lit 99) (ec7940_1180_1_762 ec7940_1180_1_156 ec7940_1180_1_92 ec7940_1180_1_392 ec7940_1180_1_449 (ec7940_1180_1_855 (nat_lit 61479) ec7940_1180_1_1097) (ec7940_1180_1_765 ec7940_1180_1_43 ec7940_1180_1_434 (nat_lit 6400) (ec7940_1180_1_756 ec7940_1180_1_117 ec7940_1180_1_43 ec7940_1180_1_568 ec7940_1180_1_754)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570 (Nat.add ec7940_1180_1_566 ec7940_1180_1_564) ec7940_1180_1_156 ec7940_1180_1_92 (Nat.mul (nat_lit 61479) ec7940_1180_1_194) (Nat.mul (nat_lit 6400) ec7940_1180_1_326) (ec7940_1180_1_662 ec7940_1180_1_86 ec7940_1180_1_194 (nat_lit 61479) (ec7940_1180_1_654 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec7940_1180_1_1028)) (ec7940_1180_1_665 ec7940_1180_1_43 ec7940_1180_1_326 (nat_lit 6400) (ec7940_1180_1_653 ec7940_1180_1_19 ec7940_1180_1_43 ec7940_1180_1_306 ec7940_1180_1_970)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1180_1_655 ec7940_1180_1_566 ec7940_1180_1_564 Bool.true Bool.false (ec7940_1180_1_666 ec7940_1180_1_532 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1180_1_655 ec7940_1180_1_181 ec7940_1180_1_90 ec7940_1180_1_299 ec7940_1180_1_413 (ec7940_1180_1_665 ec7940_1180_1_86 ec7940_1180_1_226 (nat_lit 20493) (ec7940_1180_1_653 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec7940_1180_1_1028)) (ec7940_1180_1_662 ec7940_1180_1_40 ec7940_1180_1_389 (nat_lit 12800) (ec7940_1180_1_654 ec7940_1180_1_58 ec7940_1180_1_40 ec7940_1180_1_456 ec7940_1180_1_656)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707 (Nat.add ec7940_1180_1_546 ec7940_1180_1_586) ec7940_1180_1_181 ec7940_1180_1_90 (Nat.mul (nat_lit 20493) ec7940_1180_1_213) (Nat.mul (nat_lit 12800) ec7940_1180_1_359) (ec7940_1180_1_793 ec7940_1180_1_86 ec7940_1180_1_213 (nat_lit 20493) (ec7940_1180_1_777 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec7940_1180_1_1068)) (ec7940_1180_1_788 ec7940_1180_1_40 ec7940_1180_1_359 (nat_lit 12800) (ec7940_1180_1_784 ec7940_1180_1_52 ec7940_1180_1_40 ec7940_1180_1_633 ec7940_1180_1_780)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1180_1_774 ec7940_1180_1_546 ec7940_1180_1_586 Bool.true Bool.false (ec7940_1180_1_786 ec7940_1180_1_517 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1180_1_774 ec7940_1180_1_185 ec7940_1180_1_476 ec7940_1180_1_291 ec7940_1180_1_380 (ec7940_1180_1_788 ec7940_1180_1_86 ec7940_1180_1_221 (nat_lit 69) (ec7940_1180_1_784 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec7940_1180_1_1068)) (ec7940_1180_1_793 ec7940_1180_1_469 ec7940_1180_1_279 (nat_lit 100) (ec7940_1180_1_777 ec7940_1180_1_20 ec7940_1180_1_469 ec7940_1180_1_296 ec7940_1180_1_1023)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec7940_1180_1_786 ec7940_1180_1_560 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec7940_1180_1_774 ec7940_1180_1_483 ec7940_1180_1_95 ec7940_1180_1_355 ec7940_1180_1_406 (ec7940_1180_1_788 ec7940_1180_1_469 ec7940_1180_1_272 (nat_lit 594) (ec7940_1180_1_784 ec7940_1180_1_20 ec7940_1180_1_469 ec7940_1180_1_296 ec7940_1180_1_1023)) (ec7940_1180_1_793 ec7940_1180_1_40 ec7940_1180_1_383 (nat_lit 256) (ec7940_1180_1_777 ec7940_1180_1_52 ec7940_1180_1_40 ec7940_1180_1_633 ec7940_1180_1_780)) ec7940_1180_1_345)))))) (ec7940_1180_1_666 ec7940_1180_1_534 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1180_1_655 ec7940_1180_1_80 ec7940_1180_1_43 ec7940_1180_1_417 ec7940_1180_1_282 (ec7940_1180_1_665 ec7940_1180_1_40 ec7940_1180_1_386 (nat_lit 6) (ec7940_1180_1_653 ec7940_1180_1_58 ec7940_1180_1_40 ec7940_1180_1_456 ec7940_1180_1_656)) (ec7940_1180_1_654 ec7940_1180_1_19 ec7940_1180_1_43 ec7940_1180_1_306 ec7940_1180_1_970) ec7940_1180_1_186)))))) (ec7940_1180_1_769 ec7940_1180_1_715 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1180_1_757 ec7940_1180_1_317 ec7940_1180_1_42 ec7940_1180_1_612 ec7940_1180_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec7940_1180_1_757 ec7940_1180_1_85 ec7940_1180_1_43 ec7940_1180_1_431 ec7940_1180_1_435 (ec7940_1180_1_763 ec7940_1180_1_39 ec7940_1180_1_405 (nat_lit 6) (ec7940_1180_1_752 ec7940_1180_1_62 ec7940_1180_1_39 ec7940_1180_1_457 ec7940_1180_1_1016)) (ec7940_1180_1_752 ec7940_1180_1_117 ec7940_1180_1_43 ec7940_1180_1_568 ec7940_1180_1_754)) (ec7940_1180_1_756 ec7940_1180_1_30 ec7940_1180_1_42 ec7940_1180_1_310 ec7940_1180_1_1062) ec7940_1180_1_340)))

private theorem ec7940_1180_1_1201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (ec7940_1180_1_203 p (ec7940_1180_1_474 p)) ec7940_1180_1_984 → @Eq Real (ec7940_1180_1_620 p) (ec7940_1180_1_203 p (ec7940_1180_1_474 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_776 ec7940_1180_1_984) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1155 p (ec7940_1180_1_620 p) (ec7940_1180_1_203 p (ec7940_1180_1_474 p)) ec7940_1180_1_776 ec7940_1180_1_984 (ec7940_1180_1_1150 p ec7940_1180_1_468 (ec7940_1180_1_620 p) (ec7940_1180_1_1088 p) (ec7940_1180_1_1194 p))

private theorem ec7940_1180_1_1202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1180_1_229 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 ec7940_1180_1_442) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p ec7940_1180_1_442 (ec7940_1180_1_229 p) (ec7940_1180_1_1079 p) (ec7940_1180_1_1198 p)

private theorem ec7940_1180_1_1203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (ec7940_1180_1_229 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_442) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_442 (ec7940_1180_1_229 p) (ec7940_1180_1_1079 p) (ec7940_1180_1_1198 p)

private theorem ec7940_1180_1_1204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_442 (ec7940_1180_1_1079 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_442 (ec7940_1180_1_229 p) (ec7940_1180_1_1079 p) (ec7940_1180_1_1198 p)

private theorem ec7940_1180_1_1205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) ec7940_1180_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_583 ec7940_1180_1_244) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1133 p ec7940_1180_1_244 ec7940_1180_1_40 ec7940_1180_1_814 (ec7940_1180_1_1199 p)

private theorem ec7940_1180_1_1206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_583 ec7940_1180_1_244) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1135 p ec7940_1180_1_244 ec7940_1180_1_40 ec7940_1180_1_814 (ec7940_1180_1_1199 p)

private theorem ec7940_1180_1_1207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_244 ec7940_1180_1_814 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_244 ec7940_1180_1_40 ec7940_1180_1_814 (ec7940_1180_1_1199 p)

private theorem ec7940_1180_1_1208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (ec7940_1180_1_512 p) ec7940_1180_1_704 → @Eq Real (ec7940_1180_1_512 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1180_1_175 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_703 ec7940_1180_1_704) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1138 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1180_1_175 p)) (ec7940_1180_1_512 p) ec7940_1180_1_703 ec7940_1180_1_704 (ec7940_1180_1_1144 p (ec7940_1180_1_175 p) ec7940_1180_1_690 (nat_lit 8) (ec7940_1180_1_1135 p ec7940_1180_1_357 (ec7940_1180_1_175 p) (ec7940_1180_1_972 p) (ec7940_1180_1_1195 p)))

private theorem ec7940_1180_1_1209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) ec7940_1180_1_480 ec7940_1180_1_630 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_458 p) ec7940_1180_1_480) (Nat.add ec7940_1180_1_672 ec7940_1180_1_630) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1143 p (ec7940_1180_1_458 p) ec7940_1180_1_480 ec7940_1180_1_672 ec7940_1180_1_630 (ec7940_1180_1_1133 p ec7940_1180_1_292 (ec7940_1180_1_458 p) ec7940_1180_1_863 (ec7940_1180_1_1196 p))

private theorem ec7940_1180_1_1210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (ec7940_1180_1_488 p) ec7940_1180_1_724 → @Eq Real (ec7940_1180_1_458 p) (ec7940_1180_1_488 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_675 ec7940_1180_1_724) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1140 p (ec7940_1180_1_458 p) (ec7940_1180_1_488 p) ec7940_1180_1_675 ec7940_1180_1_724 (ec7940_1180_1_1135 p ec7940_1180_1_292 (ec7940_1180_1_458 p) ec7940_1180_1_863 (ec7940_1180_1_1196 p))

private theorem ec7940_1180_1_1211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_938 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_591 p) (ec7940_1180_1_767 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_781 ec7940_1180_1_983) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1140 p (ec7940_1180_1_938 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_591 p) (ec7940_1180_1_767 p)) ec7940_1180_1_781 ec7940_1180_1_983 (ec7940_1180_1_1135 p ec7940_1180_1_509 (ec7940_1180_1_938 p) (ec7940_1180_1_1082 p) (ec7940_1180_1_1182 p)) (ec7940_1180_1_1143 p (ec7940_1180_1_591 p) (ec7940_1180_1_767 p) ec7940_1180_1_800 ec7940_1180_1_812 (ec7940_1180_1_1133 p ec7940_1180_1_538 (ec7940_1180_1_591 p) (ec7940_1180_1_1111 p) (ec7940_1180_1_1177 p)) (ec7940_1180_1_1133 p ec7940_1180_1_559 (ec7940_1180_1_767 p) (ec7940_1180_1_1120 p) (ec7940_1180_1_1134 p)))

private theorem ec7940_1180_1_1212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_1006) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_1006 Bool.false (nat_lit 1638399) (ec7940_1180_1_1155 p ec7940_1180_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_1180_1_39) ec7940_1180_1_825 ec7940_1180_1_842 (ec7940_1180_1_1150 p ec7940_1180_1_557 ec7940_1180_1_41 (ec7940_1180_1_1122 p) (ec7940_1180_1_1184 p)) (ec7940_1180_1_1158 p ec7940_1180_1_39 ec7940_1180_1_839 (nat_lit 2) (ec7940_1180_1_1183 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))))

private theorem ec7940_1180_1_1213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1180_1_40)) (Nat.mul (nat_lit 6) ec7940_1180_1_663) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1144 p ec7940_1180_1_40 ec7940_1180_1_663 (nat_lit 6) (ec7940_1180_1_1206 p)

private theorem ec7940_1180_1_1214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1180_1_40) (Nat.mul (nat_lit 256) ec7940_1180_1_664) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1141 p ec7940_1180_1_40 ec7940_1180_1_664 (nat_lit 256) (ec7940_1180_1_1205 p)

private theorem ec7940_1180_1_1215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_129 ec7940_1180_1_708 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_129 ec7940_1180_1_43 ec7940_1180_1_708 (ec7940_1180_1_1207 p)

private theorem ec7940_1180_1_1216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_583 ec7940_1180_1_129) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1135 p ec7940_1180_1_129 ec7940_1180_1_43 ec7940_1180_1_708 (ec7940_1180_1_1207 p)

private theorem ec7940_1180_1_1217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) ec7940_1180_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_583 ec7940_1180_1_129) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1133 p ec7940_1180_1_129 ec7940_1180_1_43 ec7940_1180_1_708 (ec7940_1180_1_1207 p)

private theorem ec7940_1180_1_1218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (ec7940_1180_1_87 p) ec7940_1180_1_736 → @Eq Real (ec7940_1180_1_229 p) (ec7940_1180_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_760 ec7940_1180_1_736) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1155 p (ec7940_1180_1_229 p) (ec7940_1180_1_87 p) ec7940_1180_1_760 ec7940_1180_1_736 (ec7940_1180_1_1202 p)

private theorem ec7940_1180_1_1219 :
    @LT.lt Real Real.instLT ec7940_1180_1_177 ec7940_1180_1_93 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682 (Nat.add ec7940_1180_1_600 ec7940_1180_1_930) ec7940_1180_1_177 ec7940_1180_1_93 (Nat.mul (nat_lit 3519) ec7940_1180_1_332) (Nat.mul (nat_lit 256) ec7940_1180_1_385) (ec7940_1180_1_765 ec7940_1180_1_86 ec7940_1180_1_332 (nat_lit 3519) (ec7940_1180_1_756 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec7940_1180_1_1083)) (ec7940_1180_1_763 ec7940_1180_1_42 ec7940_1180_1_385 (nat_lit 256) (ec7940_1180_1_752 ec7940_1180_1_30 ec7940_1180_1_42 ec7940_1180_1_310 ec7940_1180_1_1062)) (nat_lit 2499) ((by decide +kernel)) ec7940_1180_1_1200

private theorem ec7940_1180_1_1220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (ec7940_1180_1_596 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_428) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_428 (ec7940_1180_1_596 p) (ec7940_1180_1_1065 p) (ec7940_1180_1_1204 p)

private theorem ec7940_1180_1_1221 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_428 (ec7940_1180_1_1065 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_428 (ec7940_1180_1_596 p) (ec7940_1180_1_1065 p) (ec7940_1180_1_1204 p)

private theorem ec7940_1180_1_1222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1180_1_596 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 ec7940_1180_1_428) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p ec7940_1180_1_428 (ec7940_1180_1_596 p) (ec7940_1180_1_1065 p) (ec7940_1180_1_1204 p)

private theorem ec7940_1180_1_1223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_150 p) ec7940_1180_1_41) (Nat.add ec7940_1180_1_818 ec7940_1180_1_828) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1154 p (ec7940_1180_1_150 p) ec7940_1180_1_41 ec7940_1180_1_818 ec7940_1180_1_828 (ec7940_1180_1_1152 p ec7940_1180_1_541 (ec7940_1180_1_150 p) (ec7940_1180_1_1118 p) (ec7940_1180_1_1186 p)) (ec7940_1180_1_1152 p ec7940_1180_1_557 ec7940_1180_1_41 (ec7940_1180_1_1122 p) (ec7940_1180_1_1184 p))

private theorem ec7940_1180_1_1224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_1180_1_262 (ec7940_1180_1_159 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_744 ec7940_1180_1_759) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1142 p ec7940_1180_1_262 (ec7940_1180_1_159 p) ec7940_1180_1_744 ec7940_1180_1_759 (ec7940_1180_1_1135 p ec7940_1180_1_465 ec7940_1180_1_262 (ec7940_1180_1_1063 p) (ec7940_1180_1_1187 p)) (ec7940_1180_1_1133 p ec7940_1180_1_475 (ec7940_1180_1_159 p) (ec7940_1180_1_1077 p) (ec7940_1180_1_1185 p))

private theorem ec7940_1180_1_1225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_977 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1008 ec7940_1180_1_977) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1008 ec7940_1180_1_977 Bool.false Bool.false (ec7940_1180_1_1212 p)

private theorem ec7940_1180_1_1226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_48 ec7940_1180_1_636 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_48 ec7940_1180_1_42 ec7940_1180_1_636 (ec7940_1180_1_1215 p)

private theorem ec7940_1180_1_1227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_583 ec7940_1180_1_48) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1135 p ec7940_1180_1_48 ec7940_1180_1_42 ec7940_1180_1_636 (ec7940_1180_1_1215 p)

private theorem ec7940_1180_1_1228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) ec7940_1180_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_583 ec7940_1180_1_48) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1133 p ec7940_1180_1_48 ec7940_1180_1_42 ec7940_1180_1_636 (ec7940_1180_1_1215 p)

private theorem ec7940_1180_1_1229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) ec7940_1180_1_43 ec7940_1180_1_647 → @Eq Real ec7940_1180_1_43 ec7940_1180_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_679 ec7940_1180_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1138 p ec7940_1180_1_80 ec7940_1180_1_43 ec7940_1180_1_679 ec7940_1180_1_647 (ec7940_1180_1_1213 p)

private theorem ec7940_1180_1_1230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_695 (Nat.add ec7940_1180_1_271 ec7940_1180_1_377) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1180_1_695 ec7940_1180_1_177 ec7940_1180_1_93 ec7940_1180_1_271 ec7940_1180_1_377 (ec7940_1180_1_701 ec7940_1180_1_86 ec7940_1180_1_197 (nat_lit 3519) (ec7940_1180_1_697 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec7940_1180_1_1043)) (ec7940_1180_1_706 ec7940_1180_1_42 ec7940_1180_1_301 (nat_lit 256) (ec7940_1180_1_696 ec7940_1180_1_22 ec7940_1180_1_42 ec7940_1180_1_312 ec7940_1180_1_998)) ec7940_1180_1_1219

private theorem ec7940_1180_1_1231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_695 ec7940_1180_1_553 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_695 (Nat.add ec7940_1180_1_513 ec7940_1180_1_553) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1180_1_695 ec7940_1180_1_513 ec7940_1180_1_553 Bool.true Bool.false ec7940_1180_1_1230

private theorem ec7940_1180_1_1232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (ec7940_1180_1_620 p) ec7940_1180_1_773 → @Eq Real (ec7940_1180_1_596 p) (ec7940_1180_1_620 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_746 ec7940_1180_1_773) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1155 p (ec7940_1180_1_596 p) (ec7940_1180_1_620 p) ec7940_1180_1_746 ec7940_1180_1_773 (ec7940_1180_1_1222 p)

private theorem ec7940_1180_1_1233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1100 p) (Nat.add ec7940_1180_1_595 ec7940_1180_1_594) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1105 p ec7940_1180_1_595 ec7940_1180_1_594 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_1100 p) (ec7940_1180_1_472 p) (ec7940_1180_1_526 p) ec7940_1180_1_433 ec7940_1180_1_407 (ec7940_1180_1_1103 p ec7940_1180_1_54 (ec7940_1180_1_472 p) (ec7940_1180_1_1007 p) (ec7940_1180_1_1176 p)) (ec7940_1180_1_1101 p ec7940_1180_1_29 (ec7940_1180_1_526 p) (ec7940_1180_1_967 p) (ec7940_1180_1_1180 p)) (ec7940_1180_1_501 p)) (ec7940_1180_1_1106 p (ec7940_1180_1_952 p) (ec7940_1180_1_937 p) ec7940_1180_1_381 ec7940_1180_1_452 (ec7940_1180_1_1103 p (nat_lit 1) (ec7940_1180_1_952 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1180_1_1181 p)) (ec7940_1180_1_1101 p ec7940_1180_1_118 (ec7940_1180_1_937 p) (ec7940_1180_1_1029 p) (ec7940_1180_1_1174 p)) (ec7940_1180_1_1075 p))

private theorem ec7940_1180_1_1234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_744 ec7940_1180_1_759) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1224 p (ec7940_1180_1_1168 p)

private theorem ec7940_1180_1_1235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_414 (ec7940_1180_1_1054 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_414 (ec7940_1180_1_87 p) (ec7940_1180_1_1054 p) (ec7940_1180_1_1221 p)

private theorem ec7940_1180_1_1236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1180_1_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 ec7940_1180_1_414) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p ec7940_1180_1_414 (ec7940_1180_1_87 p) (ec7940_1180_1_1054 p) (ec7940_1180_1_1221 p)

private theorem ec7940_1180_1_1237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (ec7940_1180_1_87 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_414) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_414 (ec7940_1180_1_87 p) (ec7940_1180_1_1054 p) (ec7940_1180_1_1221 p)

private theorem ec7940_1180_1_1238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) ec7940_1180_1_24 ec7940_1180_1_286 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1132 p ec7940_1180_1_24 ec7940_1180_1_469 ec7940_1180_1_286 (ec7940_1180_1_1226 p)

private theorem ec7940_1180_1_1239 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_469) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_583 ec7940_1180_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1135 p ec7940_1180_1_24 ec7940_1180_1_469 ec7940_1180_1_286 (ec7940_1180_1_1226 p)

private theorem ec7940_1180_1_1240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) ec7940_1180_1_469 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_583 ec7940_1180_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1133 p ec7940_1180_1_24 ec7940_1180_1_469 ec7940_1180_1_286 (ec7940_1180_1_1226 p)

private theorem ec7940_1180_1_1241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) ec7940_1180_1_262 ec7940_1180_1_745 → @Eq Real ec7940_1180_1_262 ec7940_1180_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_627 ec7940_1180_1_745) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1138 p ec7940_1180_1_42 ec7940_1180_1_262 ec7940_1180_1_627 ec7940_1180_1_745 (ec7940_1180_1_1227 p)

private theorem ec7940_1180_1_1242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec7940_1180_1_695 (Nat.add ec7940_1180_1_513 ec7940_1180_1_553) (Bool.or Bool.true Bool.false) :=
  ec7940_1180_1_1231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1180_1_695 ec7940_1180_1_519 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1180_1_695 ec7940_1180_1_42 ec7940_1180_1_262 ec7940_1180_1_295 ec7940_1180_1_346 (ec7940_1180_1_697 ec7940_1180_1_22 ec7940_1180_1_42 ec7940_1180_1_312 ec7940_1180_1_998) (ec7940_1180_1_696 ec7940_1180_1_68 ec7940_1180_1_262 ec7940_1180_1_454 ec7940_1180_1_693) ec7940_1180_1_450))

private theorem ec7940_1180_1_1243 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1100 p) ec7940_1180_1_847 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1100 p) (Nat.add ec7940_1180_1_837 ec7940_1180_1_847) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1105 p ec7940_1180_1_837 ec7940_1180_1_847 Bool.false Bool.true (ec7940_1180_1_1233 p)

private theorem ec7940_1180_1_1244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) ec7940_1180_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_583 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1133 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3945572)) (ec7940_1180_1_1238 p)

private theorem ec7940_1180_1_1245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_583 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1135 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3945572)) (ec7940_1180_1_1238 p)

private theorem ec7940_1180_1_1246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 19199)) ec7940_1180_1_971) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_971 Bool.false (nat_lit 19199) (ec7940_1180_1_1234 p)

private theorem ec7940_1180_1_1247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (ec7940_1180_1_512 p) (ec7940_1180_1_938 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_699 ec7940_1180_1_775) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1137 p (ec7940_1180_1_512 p) (ec7940_1180_1_938 p) ec7940_1180_1_699 ec7940_1180_1_775 (ec7940_1180_1_1135 p ec7940_1180_1_400 (ec7940_1180_1_512 p) (ec7940_1180_1_1003 p) (ec7940_1180_1_1193 p)) (ec7940_1180_1_1133 p ec7940_1180_1_509 (ec7940_1180_1_938 p) (ec7940_1180_1_1082 p) (ec7940_1180_1_1182 p))

private theorem ec7940_1180_1_1248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1180_1_469)) (Nat.mul (nat_lit 594) ec7940_1180_1_606) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1144 p ec7940_1180_1_469 ec7940_1180_1_606 (nat_lit 594) (ec7940_1180_1_1239 p)

private theorem ec7940_1180_1_1249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1180_1_469) (Nat.mul (nat_lit 100) ec7940_1180_1_613) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1146 p (nat_lit 100) (ec7940_1180_1_1240 p)

private theorem ec7940_1180_1_1250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_1180_1_469) (Nat.mul (nat_lit 2) ec7940_1180_1_613) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1146 p (nat_lit 2) (ec7940_1180_1_1240 p)

private theorem ec7940_1180_1_1251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_1180_1_469) (Nat.mul (nat_lit 1) ec7940_1180_1_613) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1146 p (nat_lit 1) (ec7940_1180_1_1240 p)

private theorem ec7940_1180_1_1252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1180_1_87 p))) (Nat.mul (nat_lit 4) ec7940_1180_1_735) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1156 p (ec7940_1180_1_87 p) ec7940_1180_1_735 (nat_lit 4) (ec7940_1180_1_1236 p)

private theorem ec7940_1180_1_1253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) ec7940_1180_1_39 ec7940_1180_1_739 → @Eq Real ec7940_1180_1_39 ec7940_1180_1_469 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_606 ec7940_1180_1_739) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1138 p ec7940_1180_1_469 ec7940_1180_1_39 ec7940_1180_1_606 ec7940_1180_1_739 (ec7940_1180_1_1239 p)

private theorem ec7940_1180_1_1254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) ec7940_1180_1_147 ec7940_1180_1_648 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_87 p) ec7940_1180_1_147) (Nat.add ec7940_1180_1_736 ec7940_1180_1_648) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1154 p (ec7940_1180_1_87 p) ec7940_1180_1_147 ec7940_1180_1_736 ec7940_1180_1_648 (ec7940_1180_1_1237 p)

private theorem ec7940_1180_1_1255 :
    @LT.lt Real Real.instLT ec7940_1180_1_177 ec7940_1180_1_339 :=
  ec7940_1180_1_220 ec7940_1180_1_631 ec7940_1180_1_750 ec7940_1180_1_177 ec7940_1180_1_339 ec7940_1180_1_304 ec7940_1180_1_404 (ec7940_1180_1_706 ec7940_1180_1_86 ec7940_1180_1_234 (nat_lit 3519) (ec7940_1180_1_696 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec7940_1180_1_1043)) (ec7940_1180_1_701 ec7940_1180_1_262 ec7940_1180_1_347 (nat_lit 256) (ec7940_1180_1_697 ec7940_1180_1_68 ec7940_1180_1_262 ec7940_1180_1_454 ec7940_1180_1_693)) (nat_lit 0) ((by decide +kernel)) ec7940_1180_1_1242

private theorem ec7940_1180_1_1256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec7940_1180_1_565 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec7940_1180_1_437 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_96 (ec7940_1180_1_565 p) (ec7940_1180_1_437 p) (ec7940_1180_1_216 (ec7940_1180_1_862 p) (Nat.add ec7940_1180_1_303 ec7940_1180_1_722) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_565 p) (nat_lit 0) ec7940_1180_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_1180_1_886 p)) (ec7940_1180_1_894 p ec7940_1180_1_69 (ec7940_1180_1_565 p) (ec7940_1180_1_614 p) (ec7940_1180_1_899 p)) (nat_lit 0) ((by decide +kernel)) (ec7940_1180_1_910 p ec7940_1180_1_303 ec7940_1180_1_722 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_886 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_437 p) (nat_lit 0) ec7940_1180_1_228 (ec7940_1180_1_905 p) (ec7940_1180_1_896 p (nat_lit 1) (ec7940_1180_1_437 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1180_1_1089 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1180_1_420 p)).1) (ec7940_1180_1_910 p ec7940_1180_1_393 ec7940_1180_1_607 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_886 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_136 (nat_lit 0) ec7940_1180_1_305 (ec7940_1180_1_905 p) (ec7940_1180_1_896 p ec7940_1180_1_32 ec7940_1180_1_136 (ec7940_1180_1_486 p) (ec7940_1180_1_1059 p)) (ec7940_1180_1_112 ec7940_1180_1_490 ec7940_1180_1_589 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_136 (nat_lit 0) ec7940_1180_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_1180_1_574) (ec7940_1180_1_575 ec7940_1180_1_29 ec7940_1180_1_136 ec7940_1180_1_322 ec7940_1180_1_581) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_1180_1_574 ec7940_1180_1_341 ec7940_1180_1_443 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_1180_1_574 ec7940_1180_1_214 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_1180_1_574 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_86 (nat_lit 0) ec7940_1180_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_1180_1_574) (ec7940_1180_1_584 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec7940_1180_1_913) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_1180_1_574 ec7940_1180_1_140 ec7940_1180_1_136 ec7940_1180_1_242 ec7940_1180_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_1180_1_574 ec7940_1180_1_86 ec7940_1180_1_115 (nat_lit 4) (ec7940_1180_1_575 (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec7940_1180_1_913)) (ec7940_1180_1_584 ec7940_1180_1_29 ec7940_1180_1_136 ec7940_1180_1_322 ec7940_1180_1_581) ec7940_1180_1_500)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_886 p) (ec7940_1180_1_539 p) (ec7940_1180_1_565 p) ec7940_1180_1_466 ec7940_1180_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1180_1_886 p) (ec7940_1180_1_437 p) ec7940_1180_1_136 ec7940_1180_1_217 ec7940_1180_1_283 (ec7940_1180_1_894 p (nat_lit 1) (ec7940_1180_1_437 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1180_1_1089 p)) (ec7940_1180_1_894 p ec7940_1180_1_32 ec7940_1180_1_136 (ec7940_1180_1_486 p) (ec7940_1180_1_1059 p))) (ec7940_1180_1_896 p ec7940_1180_1_69 (ec7940_1180_1_565 p) (ec7940_1180_1_614 p) (ec7940_1180_1_899 p)) (ec7940_1180_1_464 p))))) (ec7940_1180_1_219 (ec7940_1180_1_858 p) (Nat.add ec7940_1180_1_604 ec7940_1180_1_459) (ec7940_1180_1_565 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1180_1_437 p)) ec7940_1180_1_351 (Nat.mul (nat_lit 2) ec7940_1180_1_240) (ec7940_1180_1_892 p ec7940_1180_1_56 (ec7940_1180_1_565 p) (ec7940_1180_1_615 p) (ec7940_1180_1_898 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_900 p) (ec7940_1180_1_437 p) ec7940_1180_1_240 (nat_lit 2) (ec7940_1180_1_889 p (nat_lit 1) (ec7940_1180_1_437 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec7940_1180_1_1090 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_900 p) ec7940_1180_1_604 ec7940_1180_1_459 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1180_1_900 p) (ec7940_1180_1_565 p) (ec7940_1180_1_539 p) ec7940_1180_1_367 ec7940_1180_1_462 (ec7940_1180_1_889 p ec7940_1180_1_56 (ec7940_1180_1_565 p) (ec7940_1180_1_615 p) (ec7940_1180_1_898 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1180_1_900 p) (ec7940_1180_1_437 p) ec7940_1180_1_136 ec7940_1180_1_218 ec7940_1180_1_281 (ec7940_1180_1_1114 p) (ec7940_1180_1_892 p ec7940_1180_1_13 ec7940_1180_1_136 (ec7940_1180_1_473 p) (ec7940_1180_1_1061 p))) (ec7940_1180_1_464 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_900 p) ec7940_1180_1_136 (ec7940_1180_1_437 p) ec7940_1180_1_329 ec7940_1180_1_218 (ec7940_1180_1_889 p ec7940_1180_1_13 ec7940_1180_1_136 (ec7940_1180_1_473 p) (ec7940_1180_1_1061 p)) (ec7940_1180_1_1114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p) (Nat.add ec7940_1180_1_543 ec7940_1180_1_650) ec7940_1180_1_136 (ec7940_1180_1_437 p) (ec7940_1180_1_166 ec7940_1180_1_53) (ec7940_1180_1_171 (nat_lit 1)) (ec7940_1180_1_790 p ec7940_1180_1_53 ec7940_1180_1_136 (ec7940_1180_1_601 p) (ec7940_1180_1_787 p)) (ec7940_1180_1_794 p (nat_lit 1) (ec7940_1180_1_437 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8000008)) (ec7940_1180_1_1070 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec7940_1180_1_803 p ec7940_1180_1_543 ec7940_1180_1_650 Bool.false Bool.true (ec7940_1180_1_799 p ec7940_1180_1_136 ec7940_1180_1_140 ec7940_1180_1_373 ec7940_1180_1_350 (ec7940_1180_1_794 p ec7940_1180_1_53 ec7940_1180_1_136 (ec7940_1180_1_601 p) (ec7940_1180_1_787 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_792 p) ec7940_1180_1_86 ec7940_1180_1_302 (nat_lit 4) (ec7940_1180_1_1069 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec7940_1180_1_136 ec7940_1180_1_140 ec7940_1180_1_500)) (ec7940_1180_1_803 p ec7940_1180_1_471 ec7940_1180_1_425 Bool.false Bool.true (ec7940_1180_1_799 p ec7940_1180_1_137 (ec7940_1180_1_437 p) ec7940_1180_1_382 ec7940_1180_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_792 p) ec7940_1180_1_86 ec7940_1180_1_323 (nat_lit 2000000) (ec7940_1180_1_794 p ec7940_1180_1_33 ec7940_1180_1_86 (ec7940_1180_1_479 p) (ec7940_1180_1_1025 p))) (ec7940_1180_1_790 p (nat_lit 1) (ec7940_1180_1_437 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8000008)) (ec7940_1180_1_1070 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec7940_1180_1_137 (ec7940_1180_1_461 p) (ec7940_1180_1_437 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p) (Nat.add ec7940_1180_1_544 ec7940_1180_1_533) ec7940_1180_1_137 (ec7940_1180_1_461 p) (Nat.mul (nat_lit 2000000) ec7940_1180_1_208) (ec7940_1180_1_169 ec7940_1180_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_808 p) ec7940_1180_1_86 ec7940_1180_1_208 (nat_lit 2000000) (ec7940_1180_1_804 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8000012)) (ec7940_1180_1_1073 p))) (ec7940_1180_1_801 p ec7940_1180_1_2 (ec7940_1180_1_461 p) ec7940_1180_1_316 (ec7940_1180_1_1027 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_808 p) ec7940_1180_1_544 ec7940_1180_1_533 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_808 p) ec7940_1180_1_510 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_808 p) ec7940_1180_1_178 (ec7940_1180_1_87 p) ec7940_1180_1_287 ec7940_1180_1_391 (ec7940_1180_1_809 p ec7940_1180_1_86 ec7940_1180_1_249 (nat_lit 1000000) (ec7940_1180_1_801 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8000012)) (ec7940_1180_1_1073 p))) (ec7940_1180_1_804 p ec7940_1180_1_66 (ec7940_1180_1_87 p) (ec7940_1180_1_625 p) (ec7940_1180_1_798 p)) (ec7940_1180_1_224 (ec7940_1180_1_89 p) (ec7940_1180_1_87 p) (ec7940_1180_1_224 ec7940_1180_1_152 (ec7940_1180_1_89 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec7940_1180_1_152 ec7940_1180_1_178 ec7940_1180_1_494) (ec7940_1180_1_388 p)) (ec7940_1180_1_333 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_808 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1180_1_87 p)) (ec7940_1180_1_461 p) ec7940_1180_1_401 ec7940_1180_1_266 (ec7940_1180_1_809 p (ec7940_1180_1_87 p) ec7940_1180_1_356 (nat_lit 2) (ec7940_1180_1_801 p ec7940_1180_1_66 (ec7940_1180_1_87 p) (ec7940_1180_1_625 p) (ec7940_1180_1_798 p))) (ec7940_1180_1_804 p ec7940_1180_1_2 (ec7940_1180_1_461 p) ec7940_1180_1_316 (ec7940_1180_1_1027 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_1180_1_461 p) (ec7940_1180_1_87 p) Bool.false (nat_lit 2) (nat_lit 0) (ec7940_1180_1_499 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1180_1_437 p) (ec7940_1180_1_461 p) (ec7940_1180_1_238 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_792 p) ec7940_1180_1_384 Bool.true (nat_lit 1999995) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_792 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_86 (nat_lit 0) ec7940_1180_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1180_1_792 p)) (ec7940_1180_1_1069 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

private theorem ec7940_1180_1_1257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (ec7940_1180_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_349) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_349 (ec7940_1180_1_563 p) (ec7940_1180_1_1032 p) (ec7940_1180_1_1235 p)

private theorem ec7940_1180_1_1258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_349 (ec7940_1180_1_1032 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_349 (ec7940_1180_1_563 p) (ec7940_1180_1_1032 p) (ec7940_1180_1_1235 p)

private theorem ec7940_1180_1_1259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1180_1_563 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 ec7940_1180_1_349) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p ec7940_1180_1_349 (ec7940_1180_1_563 p) (ec7940_1180_1_1032 p) (ec7940_1180_1_1235 p)

private theorem ec7940_1180_1_1260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1180_1_86)) (Nat.mul (nat_lit 69) ec7940_1180_1_599) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1144 p ec7940_1180_1_86 ec7940_1180_1_599 (nat_lit 69) (ec7940_1180_1_1245 p)

private theorem ec7940_1180_1_1261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) ec7940_1180_1_95 ec7940_1180_1_671 → @LE.le Real Real.instLE ec7940_1180_1_483 ec7940_1180_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_634 ec7940_1180_1_671) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1142 p ec7940_1180_1_483 ec7940_1180_1_95 ec7940_1180_1_634 ec7940_1180_1_671 (ec7940_1180_1_1248 p)

private theorem ec7940_1180_1_1262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_733 p) (Nat.add ec7940_1180_1_271 ec7940_1180_1_377) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_733 p) ec7940_1180_1_177 ec7940_1180_1_339 ec7940_1180_1_271 ec7940_1180_1_377 (ec7940_1180_1_740 p ec7940_1180_1_86 ec7940_1180_1_197 (nat_lit 3519) (ec7940_1180_1_728 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1180_1_1051 p))) (ec7940_1180_1_738 p ec7940_1180_1_262 ec7940_1180_1_301 (nat_lit 256) (ec7940_1180_1_732 p ec7940_1180_1_22 ec7940_1180_1_262 ec7940_1180_1_312 (ec7940_1180_1_1009 p))) ec7940_1180_1_1255

private theorem ec7940_1180_1_1263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_733 p) ec7940_1180_1_553 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_733 p) (Nat.add ec7940_1180_1_513 ec7940_1180_1_553) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_733 p) ec7940_1180_1_513 ec7940_1180_1_553 Bool.true Bool.false (ec7940_1180_1_1262 p)

private theorem ec7940_1180_1_1264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) ec7940_1180_1_39 ec7940_1180_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_563 p) ec7940_1180_1_39) (Nat.add ec7940_1180_1_725 ec7940_1180_1_839) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1154 p (ec7940_1180_1_563 p) ec7940_1180_1_39 ec7940_1180_1_725 ec7940_1180_1_839 (ec7940_1180_1_1257 p)

private theorem ec7940_1180_1_1265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (ec7940_1180_1_596 p) ec7940_1180_1_747 → @Eq Real (ec7940_1180_1_563 p) (ec7940_1180_1_596 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_721 ec7940_1180_1_747) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1155 p (ec7940_1180_1_563 p) (ec7940_1180_1_596 p) ec7940_1180_1_721 ec7940_1180_1_747 (ec7940_1180_1_1259 p)

private theorem ec7940_1180_1_1266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1180_1_89 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 ec7940_1180_1_274) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p ec7940_1180_1_274 (ec7940_1180_1_89 p) (ec7940_1180_1_1021 p) (ec7940_1180_1_1258 p)

private theorem ec7940_1180_1_1267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (ec7940_1180_1_89 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_274) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_274 (ec7940_1180_1_89 p) (ec7940_1180_1_1021 p) (ec7940_1180_1_1258 p)

private theorem ec7940_1180_1_1268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_274 (ec7940_1180_1_1021 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_274 (ec7940_1180_1_89 p) (ec7940_1180_1_1021 p) (ec7940_1180_1_1258 p)

private theorem ec7940_1180_1_1269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add (nat_lit 0) ec7940_1180_1_597) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1137 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_86 (nat_lit 0) ec7940_1180_1_597 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1180_1_1131 p)) (ec7940_1180_1_1244 p)

private theorem ec7940_1180_1_1270 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add (nat_lit 0) ec7940_1180_1_597) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1269 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_1180_1_1271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) ec7940_1180_1_476 ec7940_1180_1_628 → @LT.lt Real Real.instLT ec7940_1180_1_185 ec7940_1180_1_476 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_610 ec7940_1180_1_628) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1137 p ec7940_1180_1_185 ec7940_1180_1_476 ec7940_1180_1_610 ec7940_1180_1_628 (ec7940_1180_1_1260 p)

private theorem ec7940_1180_1_1272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_159 p) (ec7940_1180_1_175 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_758 ec7940_1180_1_688) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1142 p (ec7940_1180_1_159 p) (ec7940_1180_1_175 p) ec7940_1180_1_758 ec7940_1180_1_688 (ec7940_1180_1_1135 p ec7940_1180_1_475 (ec7940_1180_1_159 p) (ec7940_1180_1_1077 p) (ec7940_1180_1_1185 p)) (ec7940_1180_1_1197 p)

private theorem ec7940_1180_1_1273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 255092)) ec7940_1180_1_605) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_605 Bool.true (nat_lit 255092) (ec7940_1180_1_1270 p)

private theorem ec7940_1180_1_1274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (ec7940_1180_1_87 p) ec7940_1180_1_736 → @LE.le Real Real.instLE (ec7940_1180_1_89 p) (ec7940_1180_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_700 ec7940_1180_1_736) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1153 p (ec7940_1180_1_89 p) (ec7940_1180_1_87 p) ec7940_1180_1_700 ec7940_1180_1_736 (ec7940_1180_1_1266 p)

private theorem ec7940_1180_1_1275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (ec7940_1180_1_689 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_198 (ec7940_1180_1_689 p) (ec7940_1180_1_962 p) (ec7940_1180_1_1268 p)

private theorem ec7940_1180_1_1276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_198 (ec7940_1180_1_962 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_198 (ec7940_1180_1_689 p) (ec7940_1180_1_962 p) (ec7940_1180_1_1268 p)

private theorem ec7940_1180_1_1277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1180_1_689 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 ec7940_1180_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p ec7940_1180_1_198 (ec7940_1180_1_689 p) (ec7940_1180_1_962 p) (ec7940_1180_1_1268 p)

private theorem ec7940_1180_1_1278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_733 p) (Nat.add ec7940_1180_1_513 ec7940_1180_1_553) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1263 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_733 p) ec7940_1180_1_519 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_733 p) ec7940_1180_1_262 (ec7940_1180_1_159 p) ec7940_1180_1_295 ec7940_1180_1_346 (ec7940_1180_1_728 p ec7940_1180_1_22 ec7940_1180_1_262 ec7940_1180_1_312 (ec7940_1180_1_1009 p)) (ec7940_1180_1_732 p ec7940_1180_1_68 (ec7940_1180_1_159 p) ec7940_1180_1_527 (ec7940_1180_1_727 p)) (ec7940_1180_1_1168 p)))

private theorem ec7940_1180_1_1279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_758 ec7940_1180_1_688) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1272 p (ec7940_1180_1_1169 p)

private theorem ec7940_1180_1_1280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) ec7940_1180_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_121 ec7940_1180_1_152 (ec7940_1180_1_921 p) (ec7940_1180_1_1276 p)

private theorem ec7940_1180_1_1281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 ec7940_1180_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p ec7940_1180_1_121 ec7940_1180_1_152 (ec7940_1180_1_921 p) (ec7940_1180_1_1276 p)

private theorem ec7940_1180_1_1282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_121 (ec7940_1180_1_921 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_121 ec7940_1180_1_152 (ec7940_1180_1_921 p) (ec7940_1180_1_1276 p)

private theorem ec7940_1180_1_1283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_563 p) ec7940_1180_1_39) ec7940_1180_1_979 → @Eq Real (ec7940_1180_1_689 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_563 p) ec7940_1180_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_687 ec7940_1180_1_979) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1155 p (ec7940_1180_1_689 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_563 p) ec7940_1180_1_39) ec7940_1180_1_687 ec7940_1180_1_979 (ec7940_1180_1_1277 p)

private theorem ec7940_1180_1_1284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_175 p) (ec7940_1180_1_474 p)) (Nat.add ec7940_1180_1_810 ec7940_1180_1_797) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1154 p (ec7940_1180_1_175 p) (ec7940_1180_1_474 p) ec7940_1180_1_810 ec7940_1180_1_797 (ec7940_1180_1_1152 p ec7940_1180_1_525 (ec7940_1180_1_175 p) (ec7940_1180_1_1112 p) (ec7940_1180_1_1189 p)) (ec7940_1180_1_1152 p ec7940_1180_1_481 (ec7940_1180_1_474 p) (ec7940_1180_1_1107 p) (ec7940_1180_1_1192 p))

private theorem ec7940_1180_1_1285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_177 (ec7940_1180_1_265 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_220 (ec7940_1180_1_659 p) ec7940_1180_1_750 ec7940_1180_1_177 (ec7940_1180_1_265 p) ec7940_1180_1_304 ec7940_1180_1_404 (ec7940_1180_1_738 p ec7940_1180_1_86 ec7940_1180_1_234 (nat_lit 3519) (ec7940_1180_1_732 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1180_1_1051 p))) (ec7940_1180_1_740 p (ec7940_1180_1_159 p) ec7940_1180_1_347 (nat_lit 256) (ec7940_1180_1_728 p ec7940_1180_1_68 (ec7940_1180_1_159 p) ec7940_1180_1_527 (ec7940_1180_1_727 p))) (nat_lit 0) ((by decide +kernel)) (ec7940_1180_1_1278 p)

private theorem ec7940_1180_1_1286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 19199)) ec7940_1180_1_951) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_951 Bool.false (nat_lit 19199) (ec7940_1180_1_1279 p)

private theorem ec7940_1180_1_1287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_175 p) ec7940_1180_1_39) (Nat.add ec7940_1180_1_688 ec7940_1180_1_739) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1145 p ec7940_1180_1_39 ec7940_1180_1_688 ec7940_1180_1_739 (ec7940_1180_1_1197 p) (ec7940_1180_1_1191 p)

private theorem ec7940_1180_1_1288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_469) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 ec7940_1180_1_45) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p ec7940_1180_1_45 ec7940_1180_1_469 (ec7940_1180_1_796 p) (ec7940_1180_1_1282 p)

private theorem ec7940_1180_1_1289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_45 (ec7940_1180_1_796 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_45 ec7940_1180_1_469 (ec7940_1180_1_796 p) (ec7940_1180_1_1282 p)

private theorem ec7940_1180_1_1290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) ec7940_1180_1_469 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_45) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_45 ec7940_1180_1_469 (ec7940_1180_1_796 p) (ec7940_1180_1_1282 p)

private theorem ec7940_1180_1_1291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (ec7940_1180_1_89 p) ec7940_1180_1_702 → @LE.le Real Real.instLE ec7940_1180_1_152 (ec7940_1180_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_673 ec7940_1180_1_702) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1153 p ec7940_1180_1_152 (ec7940_1180_1_89 p) ec7940_1180_1_673 ec7940_1180_1_702 (ec7940_1180_1_1281 p)

private theorem ec7940_1180_1_1292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_710 p) (Nat.add ec7940_1180_1_271 ec7940_1180_1_418) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_710 p) ec7940_1180_1_177 (ec7940_1180_1_265 p) ec7940_1180_1_271 ec7940_1180_1_418 (ec7940_1180_1_720 p ec7940_1180_1_86 ec7940_1180_1_197 (nat_lit 3519) (ec7940_1180_1_711 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1180_1_1049 p))) (ec7940_1180_1_716 p (ec7940_1180_1_159 p) ec7940_1180_1_346 (nat_lit 256) (ec7940_1180_1_713 p ec7940_1180_1_68 (ec7940_1180_1_159 p) (ec7940_1180_1_491 p) (ec7940_1180_1_712 p))) (ec7940_1180_1_1285 p)

private theorem ec7940_1180_1_1293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_710 p) ec7940_1180_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_710 p) (Nat.add ec7940_1180_1_529 ec7940_1180_1_545) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_710 p) ec7940_1180_1_529 ec7940_1180_1_545 Bool.true Bool.false (ec7940_1180_1_1292 p)

private theorem ec7940_1180_1_1294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_150 p) (ec7940_1180_1_229 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_817 ec7940_1180_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1153 p (ec7940_1180_1_150 p) (ec7940_1180_1_229 p) ec7940_1180_1_817 ec7940_1180_1_751 (ec7940_1180_1_1150 p ec7940_1180_1_541 (ec7940_1180_1_150 p) (ec7940_1180_1_1118 p) (ec7940_1180_1_1186 p)) (ec7940_1180_1_1203 p)

private theorem ec7940_1180_1_1295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_1015 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_963 ec7940_1180_1_1015) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_963 ec7940_1180_1_1015 Bool.false Bool.false (ec7940_1180_1_1286 p)

private theorem ec7940_1180_1_1296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (ec7940_1180_1_668 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 ec7940_1180_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p ec7940_1180_1_26 (ec7940_1180_1_668 p) ec7940_1180_1_298 (ec7940_1180_1_1289 p)

private theorem ec7940_1180_1_1297 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_1180_1_668 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 ec7940_1180_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p ec7940_1180_1_26 (ec7940_1180_1_668 p) ec7940_1180_1_298 (ec7940_1180_1_1289 p)

private theorem ec7940_1180_1_1298 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) ec7940_1180_1_26 ec7940_1180_1_298 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1148 p ec7940_1180_1_26 (ec7940_1180_1_668 p) ec7940_1180_1_298 (ec7940_1180_1_1289 p)

private theorem ec7940_1180_1_1299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1180_1_469)) (Nat.mul (nat_lit 100) ec7940_1180_1_667) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1156 p ec7940_1180_1_469 ec7940_1180_1_667 (nat_lit 100) (ec7940_1180_1_1288 p)

private theorem ec7940_1180_1_1300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_1180_1_469) (Nat.mul (nat_lit 1) ec7940_1180_1_660) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1158 p ec7940_1180_1_469 ec7940_1180_1_660 (nat_lit 1) (ec7940_1180_1_1290 p)

private theorem ec7940_1180_1_1301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_563 p) ec7940_1180_1_39) (Nat.add ec7940_1180_1_725 ec7940_1180_1_839) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1264 p (ec7940_1180_1_1183 p)

private theorem ec7940_1180_1_1302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_458 p) (ec7940_1180_1_488 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_675 ec7940_1180_1_724) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1210 p (ec7940_1180_1_1133 p ec7940_1180_1_436 (ec7940_1180_1_488 p) (ec7940_1180_1_1030 p) (ec7940_1180_1_1190 p))

private theorem ec7940_1180_1_1303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_675 ec7940_1180_1_724) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1302 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1180_1_437 p) (ec7940_1180_1_461 p) (ec7940_1180_1_238 p))

private theorem ec7940_1180_1_1304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_1180_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1150 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19660883500600)) (ec7940_1180_1_1298 p)

private theorem ec7940_1180_1_1305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) ec7940_1180_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1152 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19660883500600)) (ec7940_1180_1_1298 p)

private theorem ec7940_1180_1_1306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 19660883500600) ec7940_1180_1_611 (Nat.add (Nat.add ec7940_1180_1_1164 ec7940_1180_1_1175) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec7940_1180_1_735) (ec7940_1180_1_619 ec7940_1180_1_598))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (Nat.add ec7940_1180_1_1164 ec7940_1180_1_1175) s → @LE.le Real Real.instLE (ec7940_1180_1_749 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1180_1_87 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p) (Nat.add ec7940_1180_1_1164 ec7940_1180_1_1175) (ec7940_1180_1_749 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1180_1_87 p)) (ec7940_1180_1_619 ec7940_1180_1_598) (Nat.mul (nat_lit 4) ec7940_1180_1_735) (ec7940_1180_1_1152 p ec7940_1180_1_598 (ec7940_1180_1_749 p) (ec7940_1180_1_1126 p) (ec7940_1180_1_1149 p)) (ec7940_1180_1_1252 p)

private theorem ec7940_1180_1_1307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 19660883500600) ec7940_1180_1_611 (Nat.add (Nat.add ec7940_1180_1_1164 ec7940_1180_1_1175) (Nat.mul (Nat.succ (nat_lit 1638399)) (Nat.add (Nat.mul (nat_lit 4) ec7940_1180_1_735) (ec7940_1180_1_619 ec7940_1180_1_598))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (Nat.add ec7940_1180_1_1164 ec7940_1180_1_1175) s → @LE.le Real Real.instLE (ec7940_1180_1_749 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1180_1_87 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1306 p (nat_lit 1638399)

private theorem ec7940_1180_1_1308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (Nat.add ec7940_1180_1_1164 ec7940_1180_1_1175) s → @LE.le Real Real.instLE (ec7940_1180_1_749 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1180_1_87 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1307 p ((by decide +kernel))

private theorem ec7940_1180_1_1309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)) (Nat.add ec7940_1180_1_1164 ec7940_1180_1_1175) Bool.true → @LE.le Real Real.instLE (ec7940_1180_1_749 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1180_1_87 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1308 p Bool.true

private theorem ec7940_1180_1_1310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_817 ec7940_1180_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1294 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1180_1_84 p) (ec7940_1180_1_100 p) (ec7940_1180_1_15 p).2.1 (ec7940_1180_1_1173 p))

private theorem ec7940_1180_1_1311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1180_1_262 ec7940_1180_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_627 ec7940_1180_1_745) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1241 p (ec7940_1180_1_1133 p ec7940_1180_1_465 ec7940_1180_1_262 (ec7940_1180_1_1063 p) (ec7940_1180_1_1187 p))

private theorem ec7940_1180_1_1312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_1180_1_86) ec7940_1180_1_639 → @LT.lt Real Real.instLT ec7940_1180_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_1180_1_86) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_677 ec7940_1180_1_639) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1159 p ec7940_1180_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_1180_1_86) ec7940_1180_1_677 ec7940_1180_1_639 (ec7940_1180_1_1299 p)

private theorem ec7940_1180_1_1313 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_627 ec7940_1180_1_745) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1311 p ec7940_1180_1_450

private theorem ec7940_1180_1_1314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) ec7940_1180_1_480 ec7940_1180_1_680 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_668 p) ec7940_1180_1_480) (Nat.add ec7940_1180_1_646 ec7940_1180_1_680) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1154 p (ec7940_1180_1_668 p) ec7940_1180_1_480 ec7940_1180_1_646 ec7940_1180_1_680 (ec7940_1180_1_1296 p)

private theorem ec7940_1180_1_1315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (ec7940_1180_1_689 p) ec7940_1180_1_691 → @Eq Real (ec7940_1180_1_668 p) (ec7940_1180_1_689 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_644 ec7940_1180_1_691) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1155 p (ec7940_1180_1_668 p) (ec7940_1180_1_689 p) ec7940_1180_1_644 ec7940_1180_1_691 (ec7940_1180_1_1297 p)

private theorem ec7940_1180_1_1316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_710 p) (Nat.add ec7940_1180_1_529 ec7940_1180_1_545) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1293 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_710 p) ec7940_1180_1_507 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_710 p) (ec7940_1180_1_159 p) (ec7940_1180_1_175 p) ec7940_1180_1_347 ec7940_1180_1_301 (ec7940_1180_1_711 p ec7940_1180_1_68 (ec7940_1180_1_159 p) (ec7940_1180_1_491 p) (ec7940_1180_1_712 p)) (ec7940_1180_1_713 p ec7940_1180_1_22 (ec7940_1180_1_175 p) ec7940_1180_1_312 (ec7940_1180_1_1004 p)) (ec7940_1180_1_1169 p)))

private theorem ec7940_1180_1_1317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_512 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec7940_1180_1_175 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_703 ec7940_1180_1_704) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1208 p (ec7940_1180_1_1133 p ec7940_1180_1_400 (ec7940_1180_1_512 p) (ec7940_1180_1_1003 p) (ec7940_1180_1_1193 p))

private theorem ec7940_1180_1_1318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_703 ec7940_1180_1_704) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1317 p (ec7940_1180_1_426 p).2.1

private theorem ec7940_1180_1_1319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec7940_1180_1_940) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_940 Bool.false (nat_lit 3199) (ec7940_1180_1_1303 p)

private theorem ec7940_1180_1_1320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_1180_1_86)) (Nat.mul (nat_lit 1000000) ec7940_1180_1_632) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1156 p ec7940_1180_1_86 ec7940_1180_1_632 (nat_lit 1000000) (ec7940_1180_1_1304 p)

private theorem ec7940_1180_1_1321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_1180_1_86) (Nat.mul (nat_lit 70) ec7940_1180_1_626) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1162 p (nat_lit 70) (ec7940_1180_1_1305 p)

private theorem ec7940_1180_1_1322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec7940_1180_1_86) (Nat.mul (nat_lit 1048576) ec7940_1180_1_626) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1162 p (nat_lit 1048576) (ec7940_1180_1_1305 p)

private theorem ec7940_1180_1_1323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 19199)) ec7940_1180_1_935) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_935 Bool.false (nat_lit 19199) (ec7940_1180_1_1313 p)

private theorem ec7940_1180_1_1324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_982) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_982 Bool.false (nat_lit 1638399) (ec7940_1180_1_1310 p)

private theorem ec7940_1180_1_1325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_177 (ec7940_1180_1_259 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_220 (ec7940_1180_1_643 p) (Nat.add ec7940_1180_1_529 ec7940_1180_1_545) ec7940_1180_1_177 (ec7940_1180_1_259 p) ec7940_1180_1_304 (Nat.mul (nat_lit 256) ec7940_1180_1_295) (ec7940_1180_1_716 p ec7940_1180_1_86 ec7940_1180_1_234 (nat_lit 3519) (ec7940_1180_1_713 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec7940_1180_1_1049 p))) (ec7940_1180_1_720 p (ec7940_1180_1_175 p) ec7940_1180_1_295 (nat_lit 256) (ec7940_1180_1_711 p ec7940_1180_1_22 (ec7940_1180_1_175 p) ec7940_1180_1_312 (ec7940_1180_1_1004 p))) (nat_lit 0) ((by decide +kernel)) (ec7940_1180_1_1316 p)

private theorem ec7940_1180_1_1326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1180_1_85 ec7940_1180_1_43)) (Nat.add ec7940_1180_1_748 ec7940_1180_1_642) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1180_1_1131 p) ec7940_1180_1_85 ec7940_1180_1_43 ec7940_1180_1_748 ec7940_1180_1_642 (ec7940_1180_1_1144 p ec7940_1180_1_39 ec7940_1180_1_734 (nat_lit 6) (ec7940_1180_1_1135 p ec7940_1180_1_446 ec7940_1180_1_39 (ec7940_1180_1_1052 p) (ec7940_1180_1_1188 p))) (ec7940_1180_1_1216 p)

private theorem ec7940_1180_1_1327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec7940_1180_1_944) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_944 Bool.false (nat_lit 3199) (ec7940_1180_1_1318 p)

private theorem ec7940_1180_1_1328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_931 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_945 ec7940_1180_1_931) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_945 ec7940_1180_1_931 Bool.false Bool.false (ec7940_1180_1_1319 p)

private theorem ec7940_1180_1_1329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add (nat_lit 0) ec7940_1180_1_626) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1159 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_86 (nat_lit 0) ec7940_1180_1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1180_1_1151 p)) (ec7940_1180_1_1305 p)

private theorem ec7940_1180_1_1330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add (nat_lit 0) ec7940_1180_1_626) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1329 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_1180_1_1331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) ec7940_1180_1_152 ec7940_1180_1_674 → @Eq Real ec7940_1180_1_152 ec7940_1180_1_178 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_640 ec7940_1180_1_674) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_1151 p) ec7940_1180_1_178 ec7940_1180_1_152 ec7940_1180_1_640 ec7940_1180_1_674 (ec7940_1180_1_1320 p)

private theorem ec7940_1180_1_1332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1180_1_39 ec7940_1180_1_469 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_606 ec7940_1180_1_739) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1253 p (ec7940_1180_1_1191 p)

private theorem ec7940_1180_1_1333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_606 ec7940_1180_1_739) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1332 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec7940_1180_1_1334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_1005 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_943 ec7940_1180_1_1005) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_943 ec7940_1180_1_1005 Bool.false Bool.false (ec7940_1180_1_1323 p)

private theorem ec7940_1180_1_1335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) ec7940_1180_1_42 ec7940_1180_1_622 → @Eq Real ec7940_1180_1_42 ec7940_1180_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_939 ec7940_1180_1_622) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1138 p ec7940_1180_1_317 ec7940_1180_1_42 ec7940_1180_1_939 ec7940_1180_1_622 (ec7940_1180_1_1326 p)

private theorem ec7940_1180_1_1336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_826 p) (Nat.add ec7940_1180_1_275 ec7940_1180_1_403) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_826 p) ec7940_1180_1_177 (ec7940_1180_1_259 p) ec7940_1180_1_275 ec7940_1180_1_403 (ec7940_1180_1_833 p ec7940_1180_1_86 ec7940_1180_1_235 (nat_lit 3519) (ec7940_1180_1_823 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7551024)) (ec7940_1180_1_1078 p))) (ec7940_1180_1_834 p (ec7940_1180_1_175 p) ec7940_1180_1_379 (nat_lit 256) (ec7940_1180_1_829 p ec7940_1180_1_70 (ec7940_1180_1_175 p) (ec7940_1180_1_657 p) (ec7940_1180_1_827 p))) (ec7940_1180_1_1325 p)

private theorem ec7940_1180_1_1337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_826 p) (Nat.mul (Nat.succ (nat_lit 499)) ec7940_1180_1_528) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_835 p ec7940_1180_1_528 Bool.true (nat_lit 499) (ec7940_1180_1_1336 p)

private theorem ec7940_1180_1_1338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1044 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_985 ec7940_1180_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_985 ec7940_1180_1_1044 Bool.false Bool.false (ec7940_1180_1_1324 p)

private theorem ec7940_1180_1_1339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_826 p) ec7940_1180_1_562 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_826 p) (Nat.add ec7940_1180_1_567 ec7940_1180_1_562) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_826 p) ec7940_1180_1_567 ec7940_1180_1_562 Bool.true Bool.false (ec7940_1180_1_1337 p)

private theorem ec7940_1180_1_1340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 4915144198079)) ec7940_1180_1_649) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_649 Bool.true (nat_lit 4915144198079) (ec7940_1180_1_1330 p)

private theorem ec7940_1180_1_1341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.add ec7940_1180_1_365 ec7940_1180_1_408) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_878 p ec7940_1180_1_177 (ec7940_1180_1_259 p) ec7940_1180_1_365 ec7940_1180_1_408 (ec7940_1180_1_947 p (nat_lit 3519) (ec7940_1180_1_1124 p)) (ec7940_1180_1_882 p (ec7940_1180_1_175 p) ec7940_1180_1_390 (nat_lit 256) (ec7940_1180_1_869 p ec7940_1180_1_23 (ec7940_1180_1_175 p) ec7940_1180_1_311 (ec7940_1180_1_1092 p))) (ec7940_1180_1_1325 p)

private theorem ec7940_1180_1_1342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 111999)) ec7940_1180_1_926) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_926 Bool.false (nat_lit 111999) (ec7940_1180_1_1333 p)

private theorem ec7940_1180_1_1343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.mul (Nat.succ (nat_lit 63)) ec7940_1180_1_561) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_883 p ec7940_1180_1_561 Bool.true (nat_lit 63) (ec7940_1180_1_1341 p)

private theorem ec7940_1180_1_1344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_474 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_150 p) ec7940_1180_1_41) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_802 ec7940_1180_1_1001) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1155 p (ec7940_1180_1_474 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_150 p) ec7940_1180_1_41) ec7940_1180_1_802 ec7940_1180_1_1001 (ec7940_1180_1_1150 p ec7940_1180_1_481 (ec7940_1180_1_474 p) (ec7940_1180_1_1107 p) (ec7940_1180_1_1192 p)) (ec7940_1180_1_1223 p)

private theorem ec7940_1180_1_1345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) ec7940_1180_1_925 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.add ec7940_1180_1_588 ec7940_1180_1_925) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_880 p ec7940_1180_1_588 ec7940_1180_1_925 Bool.true Bool.true (ec7940_1180_1_1343 p)

private theorem ec7940_1180_1_1346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1180_1_39 ec7940_1180_1_469 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_838 ec7940_1180_1_660) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1155 p ec7940_1180_1_39 ec7940_1180_1_469 ec7940_1180_1_838 ec7940_1180_1_660 (ec7940_1180_1_1150 p ec7940_1180_1_576 ec7940_1180_1_39 (ec7940_1180_1_1123 p) (ec7940_1180_1_1178 p)) (ec7940_1180_1_1290 p)

private theorem ec7940_1180_1_1347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_838 ec7940_1180_1_660) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1346 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec7940_1180_1_1348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_826 p) (Nat.add ec7940_1180_1_567 ec7940_1180_1_562) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1339 p (ec7940_1180_1_835 p ec7940_1180_1_536 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_826 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec7940_1180_1_175 p)) (ec7940_1180_1_515 p) ec7940_1180_1_409 ec7940_1180_1_288 (ec7940_1180_1_833 p (ec7940_1180_1_175 p) ec7940_1180_1_352 (nat_lit 500) (ec7940_1180_1_823 p ec7940_1180_1_70 (ec7940_1180_1_175 p) (ec7940_1180_1_657 p) (ec7940_1180_1_827 p))) (ec7940_1180_1_829 p ec7940_1180_1_6 (ec7940_1180_1_515 p) ec7940_1180_1_267 (ec7940_1180_1_1038 p)) (ec7940_1180_1_427 p).2.1))

private theorem ec7940_1180_1_1349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_596 p) (ec7940_1180_1_620 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_746 ec7940_1180_1_773) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1232 p (ec7940_1180_1_1152 p ec7940_1180_1_468 (ec7940_1180_1_620 p) (ec7940_1180_1_1088 p) (ec7940_1180_1_1194 p))

private theorem ec7940_1180_1_1350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_802 ec7940_1180_1_1001) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1344 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec7940_1180_1_460 p) (ec7940_1180_1_84 p) Bool.false (nat_lit 4) (nat_lit 1) (ec7940_1180_1_498 p) ((by decide +kernel))).1 (ec7940_1180_1_1173 p))

private theorem ec7940_1180_1_1351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec7940_1180_1_973) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_973 Bool.false (nat_lit 4915199) (ec7940_1180_1_1347 p)

private theorem ec7940_1180_1_1352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_144 (ec7940_1180_1_530 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p) (Nat.add ec7940_1180_1_567 ec7940_1180_1_562) ec7940_1180_1_144 (ec7940_1180_1_530 p) (Nat.mul (nat_lit 439875) ec7940_1180_1_223) (Nat.mul (nat_lit 64) ec7940_1180_1_277) (ec7940_1180_1_834 p ec7940_1180_1_86 ec7940_1180_1_223 (nat_lit 439875) (ec7940_1180_1_829 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7551024)) (ec7940_1180_1_1078 p))) (ec7940_1180_1_833 p (ec7940_1180_1_515 p) ec7940_1180_1_277 (nat_lit 64) (ec7940_1180_1_823 p ec7940_1180_1_6 (ec7940_1180_1_515 p) ec7940_1180_1_267 (ec7940_1180_1_1038 p))) (nat_lit 3) ((by decide +kernel)) (ec7940_1180_1_1348 p)

private theorem ec7940_1180_1_1353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_746 ec7940_1180_1_773) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1349 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1180_1_582 p) (ec7940_1180_1_602 p) (ec7940_1180_1_1163 p))

private theorem ec7940_1180_1_1354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_1042) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_1042 Bool.false (nat_lit 1638399) (ec7940_1180_1_1350 p)

private theorem ec7940_1180_1_1355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_175 p) ec7940_1180_1_487) (Nat.add ec7940_1180_1_688 ec7940_1180_1_624) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1145 p ec7940_1180_1_487 ec7940_1180_1_688 ec7940_1180_1_624 (ec7940_1180_1_1197 p) (ec7940_1180_1_1250 p)

private theorem ec7940_1180_1_1356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1180_1_43 ec7940_1180_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_679 ec7940_1180_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1229 p (ec7940_1180_1_1217 p)

private theorem ec7940_1180_1_1357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_679 ec7940_1180_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1356 p ec7940_1180_1_186

private theorem ec7940_1180_1_1358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_891 p) (Nat.add ec7940_1180_1_276 ec7940_1180_1_358) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_891 p) ec7940_1180_1_144 (ec7940_1180_1_530 p) ec7940_1180_1_276 ec7940_1180_1_358 (ec7940_1180_1_902 p ec7940_1180_1_86 ec7940_1180_1_247 (nat_lit 439875) (ec7940_1180_1_895 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1760012)) (ec7940_1180_1_1091 p))) (ec7940_1180_1_907 p (ec7940_1180_1_515 p) ec7940_1180_1_327 (nat_lit 64) (ec7940_1180_1_893 p ec7940_1180_1_9 (ec7940_1180_1_515 p) ec7940_1180_1_293 (ec7940_1180_1_1060 p))) (ec7940_1180_1_1352 p)

private theorem ec7940_1180_1_1359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_975) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_975 Bool.false (nat_lit 1638399) (ec7940_1180_1_1353 p)

private theorem ec7940_1180_1_1360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_891 p) ec7940_1180_1_552 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_891 p) (Nat.add ec7940_1180_1_522 ec7940_1180_1_552) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_891 p) ec7940_1180_1_522 ec7940_1180_1_552 Bool.true Bool.false (ec7940_1180_1_1358 p)

private theorem ec7940_1180_1_1361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_458 p) ec7940_1180_1_480) (Nat.add ec7940_1180_1_672 ec7940_1180_1_630) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1209 p (ec7940_1180_1_1251 p)

private theorem ec7940_1180_1_1362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_229 p) (ec7940_1180_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_760 ec7940_1180_1_736) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1218 p (ec7940_1180_1_1237 p)

private theorem ec7940_1180_1_1363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_760 ec7940_1180_1_736) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1362 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec7940_1180_1_87 p)).2

private theorem ec7940_1180_1_1364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 19199)) ec7940_1180_1_903) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_903 Bool.false (nat_lit 19199) (ec7940_1180_1_1357 p)

private theorem ec7940_1180_1_1365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_891 p) (Nat.add ec7940_1180_1_522 ec7940_1180_1_552) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1360 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_891 p) ec7940_1180_1_518 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_891 p) (ec7940_1180_1_515 p) (ec7940_1180_1_524 p) ec7940_1180_1_328 ec7940_1180_1_369 (ec7940_1180_1_895 p ec7940_1180_1_9 (ec7940_1180_1_515 p) ec7940_1180_1_293 (ec7940_1180_1_1060 p)) (ec7940_1180_1_893 p ec7940_1180_1_59 (ec7940_1180_1_524 p) (ec7940_1180_1_661 p) (ec7940_1180_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1180_1_478 p) (ec7940_1180_1_484 p) (ec7940_1180_1_200 p))))

private theorem ec7940_1180_1_1366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_968) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_968 Bool.false (nat_lit 1638399) (ec7940_1180_1_1363 p)

private theorem ec7940_1180_1_1367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_976 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_920 ec7940_1180_1_976) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_920 ec7940_1180_1_976 Bool.false Bool.false (ec7940_1180_1_1364 p)

private theorem ec7940_1180_1_1368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_488 p) (ec7940_1180_1_203 p ec7940_1180_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_723 ec7940_1180_1_946) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1140 p (ec7940_1180_1_488 p) (ec7940_1180_1_203 p ec7940_1180_1_39) ec7940_1180_1_723 ec7940_1180_1_946 (ec7940_1180_1_1135 p ec7940_1180_1_436 (ec7940_1180_1_488 p) (ec7940_1180_1_1030 p) (ec7940_1180_1_1190 p)) (ec7940_1180_1_1287 p)

private theorem ec7940_1180_1_1369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_1180_1_483 ec7940_1180_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_634 ec7940_1180_1_671) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1261 p (ec7940_1180_1_1214 p)

private theorem ec7940_1180_1_1370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_634 ec7940_1180_1_671) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1369 p ec7940_1180_1_345

private theorem ec7940_1180_1_1371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_974 ec7940_1180_1_928) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_974 ec7940_1180_1_928 Bool.false Bool.false (ec7940_1180_1_1366 p)

private theorem ec7940_1180_1_1372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_144 (ec7940_1180_1_542 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_239 (ec7940_1180_1_854 p) (Nat.add ec7940_1180_1_522 ec7940_1180_1_552) ec7940_1180_1_144 (ec7940_1180_1_542 p) ec7940_1180_1_268 (Nat.mul (nat_lit 64) ec7940_1180_1_394) (ec7940_1180_1_907 p ec7940_1180_1_86 ec7940_1180_1_231 (nat_lit 439875) (ec7940_1180_1_893 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1760012)) (ec7940_1180_1_1091 p))) (ec7940_1180_1_902 p (ec7940_1180_1_524 p) ec7940_1180_1_394 (nat_lit 64) (ec7940_1180_1_895 p ec7940_1180_1_59 (ec7940_1180_1_524 p) (ec7940_1180_1_661 p) (ec7940_1180_1_897 p))) (nat_lit 0) ((by decide +kernel)) (ec7940_1180_1_1365 p)

private theorem ec7940_1180_1_1373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_767 p) (ec7940_1180_1_203 p ec7940_1180_1_487) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_813 ec7940_1180_1_906) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1142 p (ec7940_1180_1_767 p) (ec7940_1180_1_203 p ec7940_1180_1_487) ec7940_1180_1_813 ec7940_1180_1_906 (ec7940_1180_1_1135 p ec7940_1180_1_559 (ec7940_1180_1_767 p) (ec7940_1180_1_1120 p) (ec7940_1180_1_1134 p)) (ec7940_1180_1_1355 p)

private theorem ec7940_1180_1_1374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_563 p) (ec7940_1180_1_596 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_721 ec7940_1180_1_747) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1265 p (ec7940_1180_1_1220 p)

private theorem ec7940_1180_1_1375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 449)) ec7940_1180_1_881) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_881 Bool.false (nat_lit 449) (ec7940_1180_1_1370 p)

private theorem ec7940_1180_1_1376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_723 ec7940_1180_1_946) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1368 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec7940_1180_1_461 p) (ec7940_1180_1_87 p) Bool.false (nat_lit 2) (nat_lit 1) (ec7940_1180_1_499 p) ((by decide +kernel))).1 (ec7940_1180_1_1170 p))

private theorem ec7940_1180_1_1377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_721 ec7940_1180_1_747) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1374 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1180_1_549 p) (ec7940_1180_1_582 p) (ec7940_1180_1_447 p))

private theorem ec7940_1180_1_1378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_821 p) (Nat.add ec7940_1180_1_276 ec7940_1180_1_419) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_821 p) ec7940_1180_1_144 (ec7940_1180_1_542 p) ec7940_1180_1_276 ec7940_1180_1_419 (ec7940_1180_1_836 p ec7940_1180_1_86 ec7940_1180_1_247 (nat_lit 439875) (ec7940_1180_1_831 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1760012)) (ec7940_1180_1_1076 p))) (ec7940_1180_1_832 p (ec7940_1180_1_524 p) ec7940_1180_1_369 (nat_lit 64) (ec7940_1180_1_830 p ec7940_1180_1_59 (ec7940_1180_1_524 p) (ec7940_1180_1_497 p) (ec7940_1180_1_820 p))) (ec7940_1180_1_1372 p)

private theorem ec7940_1180_1_1379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_821 p) ec7940_1180_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_821 p) (Nat.add ec7940_1180_1_537 ec7940_1180_1_548) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_821 p) ec7940_1180_1_537 ec7940_1180_1_548 Bool.true Bool.false (ec7940_1180_1_1378 p)

private theorem ec7940_1180_1_1380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_638 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_911 ec7940_1180_1_638) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_911 ec7940_1180_1_638 Bool.false Bool.true (ec7940_1180_1_1375 p)

private theorem ec7940_1180_1_1381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec7940_1180_1_1013) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_1013 Bool.false (nat_lit 3199) (ec7940_1180_1_1376 p)

private theorem ec7940_1180_1_1382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_960) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_960 Bool.false (nat_lit 1638399) (ec7940_1180_1_1377 p)

private theorem ec7940_1180_1_1383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_620 p) (ec7940_1180_1_203 p (ec7940_1180_1_474 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_776 ec7940_1180_1_984) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1201 p (ec7940_1180_1_1284 p)

private theorem ec7940_1180_1_1384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_591 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_458 p) ec7940_1180_1_480) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_806 ec7940_1180_1_879) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1142 p (ec7940_1180_1_591 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_458 p) ec7940_1180_1_480) ec7940_1180_1_806 ec7940_1180_1_879 (ec7940_1180_1_1135 p ec7940_1180_1_538 (ec7940_1180_1_591 p) (ec7940_1180_1_1111 p) (ec7940_1180_1_1177 p)) (ec7940_1180_1_1361 p)

private theorem ec7940_1180_1_1385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_89 p) (ec7940_1180_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_700 ec7940_1180_1_736) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1274 p (ec7940_1180_1_1237 p)

private theorem ec7940_1180_1_1386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_700 ec7940_1180_1_736) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1385 p (ec7940_1180_1_333 p)

private theorem ec7940_1180_1_1387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_978 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_966 ec7940_1180_1_978) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_966 ec7940_1180_1_978 Bool.false Bool.false (ec7940_1180_1_1382 p)

private theorem ec7940_1180_1_1388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_185 ec7940_1180_1_476 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_610 ec7940_1180_1_628) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1271 p (ec7940_1180_1_1249 p)

private theorem ec7940_1180_1_1389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_610 ec7940_1180_1_628) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1388 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec7940_1180_1_1390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_821 p) (Nat.add ec7940_1180_1_537 ec7940_1180_1_548) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1379 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_821 p) ec7940_1180_1_520 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_821 p) (ec7940_1180_1_524 p) (ec7940_1180_1_150 p) ec7940_1180_1_394 ec7940_1180_1_327 (ec7940_1180_1_831 p ec7940_1180_1_59 (ec7940_1180_1_524 p) (ec7940_1180_1_497 p) (ec7940_1180_1_820 p)) (ec7940_1180_1_830 p ec7940_1180_1_9 (ec7940_1180_1_150 p) ec7940_1180_1_293 (ec7940_1180_1_1039 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec7940_1180_1_478 p) (ec7940_1180_1_84 p) (ec7940_1180_1_556 p) (ec7940_1180_1_1171 p))))

private theorem ec7940_1180_1_1391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 4915174)) ec7940_1180_1_949) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_949 Bool.false (nat_lit 4915174) (ec7940_1180_1_1386 p)

private theorem ec7940_1180_1_1392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 3696)) ec7940_1180_1_856) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_856 Bool.true (nat_lit 3696) (ec7940_1180_1_1389 p)

private theorem ec7940_1180_1_1393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_948 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_865 ec7940_1180_1_948) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_865 ec7940_1180_1_948 Bool.true Bool.false (ec7940_1180_1_1392 p)

private theorem ec7940_1180_1_1394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_923 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_955 ec7940_1180_1_923) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_955 ec7940_1180_1_923 Bool.false Bool.false (ec7940_1180_1_1391 p)

private theorem ec7940_1180_1_1395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_144 (ec7940_1180_1_263 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_239 (ec7940_1180_1_766 p) (Nat.add ec7940_1180_1_537 ec7940_1180_1_548) ec7940_1180_1_144 (ec7940_1180_1_263 p) ec7940_1180_1_268 (Nat.mul (nat_lit 64) ec7940_1180_1_328) (ec7940_1180_1_832 p ec7940_1180_1_86 ec7940_1180_1_231 (nat_lit 439875) (ec7940_1180_1_830 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1760012)) (ec7940_1180_1_1076 p))) (ec7940_1180_1_836 p (ec7940_1180_1_150 p) ec7940_1180_1_328 (nat_lit 64) (ec7940_1180_1_831 p ec7940_1180_1_9 (ec7940_1180_1_150 p) ec7940_1180_1_293 (ec7940_1180_1_1039 p))) (nat_lit 0) ((by decide +kernel)) (ec7940_1180_1_1390 p)

private theorem ec7940_1180_1_1396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_776 ec7940_1180_1_984) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1383 p ((ec7940_1180_1_555 p).2.2.2.2.2.2.2.2.2.2.1 ((ec7940_1180_1_555 p).1 (ec7940_1180_1_1170 p) (ec7940_1180_1_1179 p)))

private theorem ec7940_1180_1_1397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.add ec7940_1180_1_372 ec7940_1180_1_444) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_878 p ec7940_1180_1_144 (ec7940_1180_1_263 p) ec7940_1180_1_372 ec7940_1180_1_444 (ec7940_1180_1_947 p (nat_lit 439875) (ec7940_1180_1_1124 p)) (ec7940_1180_1_882 p (ec7940_1180_1_150 p) ec7940_1180_1_432 (nat_lit 64) (ec7940_1180_1_869 p ec7940_1180_1_111 (ec7940_1180_1_150 p) (ec7940_1180_1_742 p) (ec7940_1180_1_872 p))) (ec7940_1180_1_1395 p)

private theorem ec7940_1180_1_1398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_1180_1_592) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_883 p ec7940_1180_1_592 Bool.true (nat_lit 255) (ec7940_1180_1_1397 p)

private theorem ec7940_1180_1_1399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) ec7940_1180_1_731 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.add ec7940_1180_1_616 ec7940_1180_1_731) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_880 p ec7940_1180_1_616 ec7940_1180_1_731 Bool.true Bool.false (ec7940_1180_1_1398 p)

private theorem ec7940_1180_1_1400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_1033) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_1033 Bool.false (nat_lit 1638399) (ec7940_1180_1_1396 p)

private theorem ec7940_1180_1_1401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_1180_1_152 (ec7940_1180_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_673 ec7940_1180_1_702) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1291 p (ec7940_1180_1_1267 p)

private theorem ec7940_1180_1_1402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_673 ec7940_1180_1_702) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1401 p (ec7940_1180_1_388 p)

private theorem ec7940_1180_1_1403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1180_1_42 ec7940_1180_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_939 ec7940_1180_1_622) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1335 p (ec7940_1180_1_1228 p)

private theorem ec7940_1180_1_1404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_939 ec7940_1180_1_622) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1403 p ec7940_1180_1_340

private theorem ec7940_1180_1_1405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 4915174)) ec7940_1180_1_932) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_932 Bool.false (nat_lit 4915174) (ec7940_1180_1_1402 p)

private theorem ec7940_1180_1_1406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1086 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1036 ec7940_1180_1_1086) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1036 ec7940_1180_1_1086 Bool.false Bool.false (ec7940_1180_1_1400 p)

private theorem ec7940_1180_1_1407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_87 p) ec7940_1180_1_147) (Nat.add ec7940_1180_1_736 ec7940_1180_1_648) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1254 p (ec7940_1180_1_1322 p)

private theorem ec7940_1180_1_1408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 19199)) ec7940_1180_1_1002) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_1002 Bool.false (nat_lit 19199) (ec7940_1180_1_1404 p)

private theorem ec7940_1180_1_1409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1008 ec7940_1180_1_977) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1225 p (ec7940_1180_1_1351 p)

private theorem ec7940_1180_1_1410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_668 p) (ec7940_1180_1_689 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_644 ec7940_1180_1_691) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1315 p (ec7940_1180_1_1275 p)

private theorem ec7940_1180_1_1411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_644 ec7940_1180_1_691) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1410 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec7940_1180_1_652 p) (ec7940_1180_1_676 p) (ec7940_1180_1_580 p))

private theorem ec7940_1180_1_1412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real (ec7940_1180_1_689 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_563 p) ec7940_1180_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_687 ec7940_1180_1_979) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1283 p (ec7940_1180_1_1301 p)

private theorem ec7940_1180_1_1413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.add ec7940_1180_1_616 ec7940_1180_1_731) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1399 p (ec7940_1180_1_883 p ec7940_1180_1_705 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_873 p) (ec7940_1180_1_203 p (ec7940_1180_1_150 p)) (ec7940_1180_1_463 p) ec7940_1180_1_569 ec7940_1180_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1180_1_873 p) (ec7940_1180_1_175 p) (ec7940_1180_1_150 p) ec7940_1180_1_378 ec7940_1180_1_429 (ec7940_1180_1_875 p ec7940_1180_1_23 (ec7940_1180_1_175 p) ec7940_1180_1_311 (ec7940_1180_1_1092 p)) (ec7940_1180_1_875 p ec7940_1180_1_111 (ec7940_1180_1_150 p) (ec7940_1180_1_742 p) (ec7940_1180_1_872 p))) (ec7940_1180_1_869 p ec7940_1180_1_76 (ec7940_1180_1_463 p) (ec7940_1180_1_492 p) (ec7940_1180_1_1055 p)) ((ec7940_1180_1_398 p).2.2.2.2.2.2.2.2.2.2.1 ((ec7940_1180_1_398 p).1 (ec7940_1180_1_1170 p) (ec7940_1180_1_1173 p)))))

private theorem ec7940_1180_1_1414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_917) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_917 Bool.false (nat_lit 1638399) (ec7940_1180_1_1411 p)

private theorem ec7940_1180_1_1415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @Eq Real ec7940_1180_1_152 ec7940_1180_1_178 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_640 ec7940_1180_1_674) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1331 p (ec7940_1180_1_1280 p)

private theorem ec7940_1180_1_1416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_640 ec7940_1180_1_674) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1415 p ec7940_1180_1_494

private theorem ec7940_1180_1_1417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_1180_1_1151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_668 p) ec7940_1180_1_480) (Nat.add ec7940_1180_1_646 ec7940_1180_1_680) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1314 p (ec7940_1180_1_1300 p)

private theorem ec7940_1180_1_1418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 4915174)) ec7940_1180_1_909) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_909 Bool.false (nat_lit 4915174) (ec7940_1180_1_1416 p)

private theorem ec7940_1180_1_1419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_1180_1_86) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_677 ec7940_1180_1_639) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1312 p (ec7940_1180_1_1321 p)

private theorem ec7940_1180_1_1420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_677 ec7940_1180_1_639) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1419 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec7940_1180_1_1421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_687 ec7940_1180_1_979) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1412 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec7940_1180_1_676 p) (ec7940_1180_1_549 p) Bool.false (nat_lit 2) (nat_lit 1) (ec7940_1180_1_694 p) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_582 p) (ec7940_1180_1_549 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec7940_1180_1_438 p) (ec7940_1180_1_87 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_460 p) (ec7940_1180_1_438 p) (ec7940_1180_1_1179 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1180_1_438 p) (ec7940_1180_1_460 p) (ec7940_1180_1_190 p))) (ec7940_1180_1_1170 p)) (ec7940_1180_1_866 p)))

private theorem ec7940_1180_1_1422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_920 ec7940_1180_1_976) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1367 p (ec7940_1180_1_1246 p)

private theorem ec7940_1180_1_1423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec7940_1180_1_904) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_904 Bool.true (nat_lit 65535) (ec7940_1180_1_1420 p)

private theorem ec7940_1180_1_1424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_1024) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_1024 Bool.false (nat_lit 1638399) (ec7940_1180_1_1421 p)

private theorem ec7940_1180_1_1425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_1071 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_1045 ec7940_1180_1_1071) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_1045 ec7940_1180_1_1071 Bool.false Bool.false (ec7940_1180_1_1422 p)

private theorem ec7940_1180_1_1426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_749 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_668 p) ec7940_1180_1_480) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_841 ec7940_1180_1_908) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1153 p (ec7940_1180_1_749 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_668 p) ec7940_1180_1_480) ec7940_1180_1_841 ec7940_1180_1_908 (ec7940_1180_1_1150 p ec7940_1180_1_598 (ec7940_1180_1_749 p) (ec7940_1180_1_1126 p) (ec7940_1180_1_1149 p)) (ec7940_1180_1_1417 p)

private theorem ec7940_1180_1_1427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_942 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_924 ec7940_1180_1_942) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_924 ec7940_1180_1_942 Bool.true Bool.false (ec7940_1180_1_1423 p)

private theorem ec7940_1180_1_1428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1019 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1026 ec7940_1180_1_1019) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1026 ec7940_1180_1_1019 Bool.false Bool.false (ec7940_1180_1_1424 p)

private theorem ec7940_1180_1_1429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_945 ec7940_1180_1_931) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1328 p (ec7940_1180_1_1342 p)

private theorem ec7940_1180_1_1430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_806 ec7940_1180_1_879) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1384 p (ec7940_1180_1_1256 p)

private theorem ec7940_1180_1_1431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_1180_1_175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_87 p) ec7940_1180_1_147) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_819 ec7940_1180_1_934) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1159 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_1180_1_175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_87 p) ec7940_1180_1_147) ec7940_1180_1_819 ec7940_1180_1_934 (ec7940_1180_1_1156 p (ec7940_1180_1_175 p) ec7940_1180_1_811 (nat_lit 65536) (ec7940_1180_1_1150 p ec7940_1180_1_525 (ec7940_1180_1_175 p) (ec7940_1180_1_1112 p) (ec7940_1180_1_1189 p))) (ec7940_1180_1_1407 p)

private theorem ec7940_1180_1_1432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_819 ec7940_1180_1_934) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1431 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec7940_1180_1_87 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1180_1_36 p)).1)

private theorem ec7940_1180_1_1433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_1057 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_1040 ec7940_1180_1_1057) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_1040 ec7940_1180_1_1057 Bool.false Bool.false (ec7940_1180_1_1429 p)

private theorem ec7940_1180_1_1434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_911 ec7940_1180_1_638) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1380 p (ec7940_1180_1_1273 p)

private theorem ec7940_1180_1_1435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec7940_1180_1_1010) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1136 p ec7940_1180_1_1010 Bool.false (nat_lit 3199) (ec7940_1180_1_1430 p)

private theorem ec7940_1180_1_1436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 24)) ec7940_1180_1_1018) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_1018 Bool.true (nat_lit 24) (ec7940_1180_1_1432 p)

private theorem ec7940_1180_1_1437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_1031 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_987 ec7940_1180_1_1031) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_987 ec7940_1180_1_1031 Bool.true Bool.true (ec7940_1180_1_1434 p)

private theorem ec7940_1180_1_1438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_670 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1020 ec7940_1180_1_670) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1020 ec7940_1180_1_670 Bool.true Bool.true (ec7940_1180_1_1436 p)

private theorem ec7940_1180_1_1439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_985 ec7940_1180_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1338 p (ec7940_1180_1_1354 p)

private theorem ec7940_1180_1_1440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_963 ec7940_1180_1_1015) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1295 p (ec7940_1180_1_1381 p)

private theorem ec7940_1180_1_1441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1085 ec7940_1180_1_1121) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1085 ec7940_1180_1_1121 Bool.false Bool.false (ec7940_1180_1_1439 p)

private theorem ec7940_1180_1_1442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_865 ec7940_1180_1_948) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1393 p (ec7940_1180_1_1327 p)

private theorem ec7940_1180_1_1443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_966 ec7940_1180_1_978) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1387 p (ec7940_1180_1_1359 p)

private theorem ec7940_1180_1_1444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1066 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1053 ec7940_1180_1_1066) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1053 ec7940_1180_1_1066 Bool.false Bool.false (ec7940_1180_1_1443 p)

private theorem ec7940_1180_1_1445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_943 ec7940_1180_1_1005) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1334 p (ec7940_1180_1_1408 p)

private theorem ec7940_1180_1_1446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_873 p) (Nat.add ec7940_1180_1_588 ec7940_1180_1_925) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1345 p (ec7940_1180_1_1413 p)

private theorem ec7940_1180_1_1447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_143 (ec7940_1180_1_482 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p) (Nat.add ec7940_1180_1_588 ec7940_1180_1_925) ec7940_1180_1_143 (ec7940_1180_1_482 p) (Nat.mul (nat_lit 1763019) ec7940_1180_1_297) (Nat.mul (nat_lit 256) ec7940_1180_1_412) (ec7940_1180_1_882 p ec7940_1180_1_86 ec7940_1180_1_297 (nat_lit 1763019) (ec7940_1180_1_869 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 451529472)) (ec7940_1180_1_1117 p))) (ec7940_1180_1_877 p (ec7940_1180_1_463 p) ec7940_1180_1_412 (nat_lit 256) (ec7940_1180_1_875 p ec7940_1180_1_76 (ec7940_1180_1_463 p) (ec7940_1180_1_492 p) (ec7940_1180_1_1055 p))) (nat_lit 63) ((by decide +kernel)) (ec7940_1180_1_1446 p)

private theorem ec7940_1180_1_1448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_849 p) (Nat.add ec7940_1180_1_330 ec7940_1180_1_374) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_857 p ec7940_1180_1_143 (ec7940_1180_1_482 p) ec7940_1180_1_330 ec7940_1180_1_374 (ec7940_1180_1_859 p ec7940_1180_1_86 ec7940_1180_1_245 (nat_lit 1763019) (ec7940_1180_1_852 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 462231962624)) (ec7940_1180_1_1084 p))) (ec7940_1180_1_860 p (ec7940_1180_1_463 p) ec7940_1180_1_307 (nat_lit 256) (ec7940_1180_1_850 p ec7940_1180_1_5 (ec7940_1180_1_463 p) ec7940_1180_1_284 (ec7940_1180_1_1050 p))) (ec7940_1180_1_1447 p)

private theorem ec7940_1180_1_1449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_849 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec7940_1180_1_521) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_861 p ec7940_1180_1_521 Bool.true (nat_lit 65535) (ec7940_1180_1_1448 p)

private theorem ec7940_1180_1_1450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_849 p) ec7940_1180_1_669 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_849 p) (Nat.add ec7940_1180_1_551 ec7940_1180_1_669) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_849 p) ec7940_1180_1_551 ec7940_1180_1_669 Bool.true Bool.true (ec7940_1180_1_1449 p)

private theorem ec7940_1180_1_1451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_974 ec7940_1180_1_928) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1371 p (ec7940_1180_1_1414 p)

private theorem ec7940_1180_1_1452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_849 p) (Nat.add ec7940_1180_1_551 ec7940_1180_1_669) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1450 p (ec7940_1180_1_861 p ec7940_1180_1_641 Bool.true (nat_lit 255) (ec7940_1180_1_857 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_1180_1_463 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_451 p) ec7940_1180_1_147) ec7940_1180_1_362 ec7940_1180_1_511 (ec7940_1180_1_859 p (ec7940_1180_1_463 p) ec7940_1180_1_325 (nat_lit 65536) (ec7940_1180_1_852 p ec7940_1180_1_5 (ec7940_1180_1_463 p) ec7940_1180_1_284 (ec7940_1180_1_1050 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1180_1_849 p) (ec7940_1180_1_451 p) ec7940_1180_1_147 ec7940_1180_1_363 ec7940_1180_1_270 (ec7940_1180_1_850 p ec7940_1180_1_51 (ec7940_1180_1_451 p) (ec7940_1180_1_623 p) (ec7940_1180_1_851 p)) (ec7940_1180_1_927 p (nat_lit 1048576) (ec7940_1180_1_1109 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec7940_1180_1_451 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_815 p) (Nat.add ec7940_1180_1_214 ec7940_1180_1_445) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_451 p) (nat_lit 0) ec7940_1180_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_1180_1_845 p)) (ec7940_1180_1_843 p ec7940_1180_1_29 (ec7940_1180_1_451 p) (ec7940_1180_1_645 p) (ec7940_1180_1_846 p)) (nat_lit 3) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_845 p) ec7940_1180_1_214 ec7940_1180_1_445 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_845 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_602 p) (nat_lit 0) ec7940_1180_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1180_1_845 p)) (ec7940_1180_1_844 p (nat_lit 1) (ec7940_1180_1_602 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1180_1_1047 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_582 p) (ec7940_1180_1_602 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_549 p) (ec7940_1180_1_582 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1180_1_505 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1180_1_549 p) (ec7940_1180_1_582 p) (ec7940_1180_1_447 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1180_1_582 p) (ec7940_1180_1_602 p) (ec7940_1180_1_1163 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1180_1_845 p) (ec7940_1180_1_602 p) (ec7940_1180_1_470 p) ec7940_1180_1_115 ec7940_1180_1_285 (ec7940_1180_1_843 p (nat_lit 1) (ec7940_1180_1_602 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1180_1_1047 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_845 p) (ec7940_1180_1_451 p) ec7940_1180_1_187 (nat_lit 4) (ec7940_1180_1_844 p ec7940_1180_1_29 (ec7940_1180_1_451 p) (ec7940_1180_1_645 p) (ec7940_1180_1_846 p))) (ec7940_1180_1_1058 p)))))))

private theorem ec7940_1180_1_1453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1020 ec7940_1180_1_670) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1438 p (ec7940_1180_1_1340 p)

private theorem ec7940_1180_1_1454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_157 (ec7940_1180_1_451 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p) (Nat.add ec7940_1180_1_551 ec7940_1180_1_669) ec7940_1180_1_157 (ec7940_1180_1_451 p) (Nat.mul (nat_lit 450284288) ec7940_1180_1_243) (ec7940_1180_1_138 ec7940_1180_1_51) (ec7940_1180_1_927 p (nat_lit 450284288) (ec7940_1180_1_1109 p)) (ec7940_1180_1_852 p ec7940_1180_1_51 (ec7940_1180_1_451 p) (ec7940_1180_1_623 p) (ec7940_1180_1_851 p)) (nat_lit 255) ((by decide +kernel)) (ec7940_1180_1_1452 p)

private theorem ec7940_1180_1_1455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_919 p) (Nat.add ec7940_1180_1_273 ec7940_1180_1_376) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_919 p) ec7940_1180_1_157 (ec7940_1180_1_451 p) ec7940_1180_1_273 ec7940_1180_1_376 (ec7940_1180_1_922 p ec7940_1180_1_86 ec7940_1180_1_189 (nat_lit 450284288) (ec7940_1180_1_914 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7204548628)) (ec7940_1180_1_1098 p))) (ec7940_1180_1_918 p ec7940_1180_1_61 (ec7940_1180_1_451 p) (ec7940_1180_1_726 p) (ec7940_1180_1_916 p)) (ec7940_1180_1_1454 p)

private theorem ec7940_1180_1_1456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_919 p) (Nat.mul (Nat.succ (nat_lit 3)) ec7940_1180_1_523) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_919 p) ec7940_1180_1_523 Bool.true (nat_lit 3) (ec7940_1180_1_1455 p)

private theorem ec7940_1180_1_1457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1035 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1048 ec7940_1180_1_1035) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1048 ec7940_1180_1_1035 Bool.true Bool.true (ec7940_1180_1_1453 p)

private theorem ec7940_1180_1_1458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_919 p) ec7940_1180_1_531 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_919 p) (Nat.add ec7940_1180_1_550 ec7940_1180_1_531) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_919 p) ec7940_1180_1_550 ec7940_1180_1_531 Bool.true Bool.false (ec7940_1180_1_1456 p)

private theorem ec7940_1180_1_1459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_919 p) (Nat.add ec7940_1180_1_550 ec7940_1180_1_531) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1458 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_919 p) (ec7940_1180_1_470 p) (ec7940_1180_1_602 p) ec7940_1180_1_402 ec7940_1180_1_269 (ec7940_1180_1_922 p (ec7940_1180_1_451 p) ec7940_1180_1_387 (nat_lit 4) (ec7940_1180_1_914 p ec7940_1180_1_61 (ec7940_1180_1_451 p) (ec7940_1180_1_726 p) (ec7940_1180_1_916 p))) (ec7940_1180_1_918 p ec7940_1180_1_16 (ec7940_1180_1_602 p) ec7940_1180_1_289 (ec7940_1180_1_1064 p)) (ec7940_1180_1_1058 p))

private theorem ec7940_1180_1_1460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_955 ec7940_1180_1_923) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1394 p (ec7940_1180_1_1418 p)

private theorem ec7940_1180_1_1461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_179 (ec7940_1180_1_602 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p) (Nat.add ec7940_1180_1_550 ec7940_1180_1_531) ec7940_1180_1_179 (ec7940_1180_1_602 p) (Nat.mul (nat_lit 1801137152) ec7940_1180_1_222) (ec7940_1180_1_182 ec7940_1180_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_919 p) ec7940_1180_1_86 ec7940_1180_1_222 (nat_lit 1801137152) (ec7940_1180_1_918 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7204548628)) (ec7940_1180_1_1098 p))) (ec7940_1180_1_914 p ec7940_1180_1_16 (ec7940_1180_1_602 p) ec7940_1180_1_289 (ec7940_1180_1_1064 p)) (nat_lit 0) ((by decide +kernel)) (ec7940_1180_1_1459 p)

private theorem ec7940_1180_1_1462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1046 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1041 ec7940_1180_1_1046) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1041 ec7940_1180_1_1046 Bool.false Bool.false (ec7940_1180_1_1460 p)

private theorem ec7940_1180_1_1463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_602 p) (ec7940_1180_1_582 p) → @LT.lt Real Real.instLT ec7940_1180_1_179 (ec7940_1180_1_582 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_188 (ec7940_1180_1_602 p) (ec7940_1180_1_582 p) (ec7940_1180_1_1461 p)

private theorem ec7940_1180_1_1464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_179 (ec7940_1180_1_582 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1463 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1180_1_582 p) (ec7940_1180_1_602 p) (ec7940_1180_1_1163 p))

private theorem ec7940_1180_1_1465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_582 p) (ec7940_1180_1_549 p) → @LT.lt Real Real.instLT ec7940_1180_1_179 (ec7940_1180_1_549 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_188 (ec7940_1180_1_582 p) (ec7940_1180_1_549 p) (ec7940_1180_1_1464 p)

private theorem ec7940_1180_1_1466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_179 (ec7940_1180_1_549 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1465 p (ec7940_1180_1_866 p)

private theorem ec7940_1180_1_1467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_958 p) (Nat.add ec7940_1180_1_324 ec7940_1180_1_395) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_958 p) ec7940_1180_1_179 (ec7940_1180_1_549 p) ec7940_1180_1_324 ec7940_1180_1_395 (ec7940_1180_1_964 p ec7940_1180_1_86 ec7940_1180_1_206 (nat_lit 1801137152) (ec7940_1180_1_961 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14409097228)) (ec7940_1180_1_1116 p))) (ec7940_1180_1_956 p ec7940_1180_1_47 (ec7940_1180_1_549 p) (ec7940_1180_1_805 p) (ec7940_1180_1_959 p)) (ec7940_1180_1_1466 p)

private theorem ec7940_1180_1_1468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_958 p) (Nat.mul (Nat.succ (nat_lit 1)) ec7940_1180_1_506) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_958 p) ec7940_1180_1_506 Bool.true (nat_lit 1) (ec7940_1180_1_1467 p)

private theorem ec7940_1180_1_1469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_958 p) ec7940_1180_1_535 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_958 p) (Nat.add ec7940_1180_1_547 ec7940_1180_1_535) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_958 p) ec7940_1180_1_547 ec7940_1180_1_535 Bool.true Bool.false (ec7940_1180_1_1468 p)

private theorem ec7940_1180_1_1470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_958 p) (Nat.add ec7940_1180_1_547 ec7940_1180_1_535) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1469 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_958 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1180_1_549 p)) (ec7940_1180_1_676 p) ec7940_1180_1_415 ec7940_1180_1_319 (ec7940_1180_1_964 p (ec7940_1180_1_549 p) ec7940_1180_1_348 (nat_lit 2) (ec7940_1180_1_961 p ec7940_1180_1_47 (ec7940_1180_1_549 p) (ec7940_1180_1_805 p) (ec7940_1180_1_959 p))) (ec7940_1180_1_956 p ec7940_1180_1_17 (ec7940_1180_1_676 p) ec7940_1180_1_280 (ec7940_1180_1_1080 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_1180_1_676 p) (ec7940_1180_1_549 p) Bool.false (nat_lit 2) (nat_lit 0) (ec7940_1180_1_694 p)))

private theorem ec7940_1180_1_1471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_924 ec7940_1180_1_942) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1427 p (ec7940_1180_1_1405 p)

private theorem ec7940_1180_1_1472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_151 (ec7940_1180_1_676 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p) (Nat.add ec7940_1180_1_547 ec7940_1180_1_535) ec7940_1180_1_151 (ec7940_1180_1_676 p) (Nat.mul (nat_lit 3602274304) ec7940_1180_1_209) (ec7940_1180_1_148 ec7940_1180_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_1180_1_958 p) ec7940_1180_1_86 ec7940_1180_1_209 (nat_lit 3602274304) (ec7940_1180_1_956 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14409097228)) (ec7940_1180_1_1116 p))) (ec7940_1180_1_961 p ec7940_1180_1_17 (ec7940_1180_1_676 p) ec7940_1180_1_280 (ec7940_1180_1_1080 p)) (nat_lit 0) ((by decide +kernel)) (ec7940_1180_1_1470 p)

private theorem ec7940_1180_1_1473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_676 p) (ec7940_1180_1_652 p) → @LT.lt Real Real.instLT ec7940_1180_1_151 (ec7940_1180_1_652 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec7940_1180_1_151 (ec7940_1180_1_676 p) (ec7940_1180_1_652 p) (ec7940_1180_1_1472 p)

private theorem ec7940_1180_1_1474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LT.lt Real Real.instLT ec7940_1180_1_151 (ec7940_1180_1_652 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1473 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1180_1_652 p) (ec7940_1180_1_676 p) (ec7940_1180_1_580 p))

private theorem ec7940_1180_1_1475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_874 p) (Nat.add ec7940_1180_1_315 ec7940_1180_1_320) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_884 p ec7940_1180_1_151 (ec7940_1180_1_652 p) ec7940_1180_1_315 ec7940_1180_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_874 p) ec7940_1180_1_86 ec7940_1180_1_202 (nat_lit 3602274304) (ec7940_1180_1_870 p (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14409097224)) (ec7940_1180_1_1093 p))) (ec7940_1180_1_867 p ec7940_1180_1_12 (ec7940_1180_1_652 p) ec7940_1180_1_278 (ec7940_1180_1_1056 p)) (ec7940_1180_1_1474 p)

private theorem ec7940_1180_1_1476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_874 p) ec7940_1180_1_399 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_874 p) (Nat.add ec7940_1180_1_477 ec7940_1180_1_399) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_885 p ec7940_1180_1_477 ec7940_1180_1_399 Bool.true Bool.true (ec7940_1180_1_1475 p)

private theorem ec7940_1180_1_1477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_874 p) (Nat.add ec7940_1180_1_477 ec7940_1180_1_399) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1476 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_1180_1_874 p) ec7940_1180_1_314 Bool.true (nat_lit 3602274302) (ec7940_1180_1_884 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_86 (nat_lit 0) ec7940_1180_1_192 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_1180_1_874 p)) (ec7940_1180_1_1113 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec7940_1180_1_1478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_874 p) (Nat.add ec7940_1180_1_485 ec7940_1180_1_637) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_885 p ec7940_1180_1_485 ec7940_1180_1_637 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_874 p) ec7940_1180_1_139 ec7940_1180_1_86 ec7940_1180_1_360 ec7940_1180_1_192 (ec7940_1180_1_870 p ec7940_1180_1_71 ec7940_1180_1_139 (ec7940_1180_1_768 p) (ec7940_1180_1_868 p)) (ec7940_1180_1_1113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec7940_1180_1_139 ec7940_1180_1_86 ec7940_1180_1_496)) (ec7940_1180_1_1477 p)

private theorem ec7940_1180_1_1479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE ec7940_1180_1_139 (ec7940_1180_1_652 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p) (Nat.add ec7940_1180_1_485 ec7940_1180_1_637) ec7940_1180_1_139 (ec7940_1180_1_652 p) (ec7940_1180_1_184 ec7940_1180_1_71) (ec7940_1180_1_145 ec7940_1180_1_12) (ec7940_1180_1_867 p ec7940_1180_1_71 ec7940_1180_1_139 (ec7940_1180_1_768 p) (ec7940_1180_1_868 p)) (ec7940_1180_1_870 p ec7940_1180_1_12 (ec7940_1180_1_652 p) ec7940_1180_1_278 (ec7940_1180_1_1056 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec7940_1180_1_1478 p)

private theorem ec7940_1180_1_1480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_989 p) (Nat.add ec7940_1180_1_367 ec7940_1180_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_989 p) ec7940_1180_1_139 (ec7940_1180_1_652 p) ec7940_1180_1_367 ec7940_1180_1_281 (ec7940_1180_1_997 p ec7940_1180_1_56 ec7940_1180_1_139 (ec7940_1180_1_954 p) (ec7940_1180_1_993 p)) (ec7940_1180_1_1130 p) (ec7940_1180_1_1479 p)

private theorem ec7940_1180_1_1481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_989 p) (Nat.add ec7940_1180_1_603 ec7940_1180_1_508) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_1180_1_989 p) ec7940_1180_1_603 ec7940_1180_1_508 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_1180_1_989 p) (ec7940_1180_1_741 p) (ec7940_1180_1_719 p) ec7940_1180_1_240 ec7940_1180_1_514 (ec7940_1180_1_997 p (nat_lit 1) (ec7940_1180_1_741 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec7940_1180_1_1128 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_1180_1_989 p) (ec7940_1180_1_652 p) ec7940_1180_1_139 ec7940_1180_1_281 ec7940_1180_1_351 (ec7940_1180_1_1130 p) (ec7940_1180_1_995 p ec7940_1180_1_56 ec7940_1180_1_139 (ec7940_1180_1_954 p) (ec7940_1180_1_993 p))) (ec7940_1180_1_678 p)) (ec7940_1180_1_1480 p)

private theorem ec7940_1180_1_1482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_741 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1180_1_652 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_219 (ec7940_1180_1_981 p) (Nat.add ec7940_1180_1_603 ec7940_1180_1_508) (ec7940_1180_1_741 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1180_1_652 p)) ec7940_1180_1_218 (Nat.mul (nat_lit 2) ec7940_1180_1_329) (ec7940_1180_1_995 p (nat_lit 1) (ec7940_1180_1_741 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec7940_1180_1_1128 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_1180_1_989 p) (ec7940_1180_1_652 p) ec7940_1180_1_329 (nat_lit 2) (ec7940_1180_1_997 p ec7940_1180_1_13 (ec7940_1180_1_652 p) (ec7940_1180_1_772 p) (ec7940_1180_1_1094 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec7940_1180_1_1481 p)

private theorem ec7940_1180_1_1483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_1045 ec7940_1180_1_1071) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1425 p (ec7940_1180_1_1440 p)

private theorem ec7940_1180_1_1484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_1127 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_1115 ec7940_1180_1_1127) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_1115 ec7940_1180_1_1127 Bool.false Bool.true (ec7940_1180_1_1483 p)

private theorem ec7940_1180_1_1485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1053 ec7940_1180_1_1066) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1444 p (ec7940_1180_1_1409 p)

private theorem ec7940_1180_1_1486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec7940_1180_1_741 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec7940_1180_1_652 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_96 (ec7940_1180_1_741 p) (ec7940_1180_1_652 p) (ec7940_1180_1_216 (ec7940_1180_1_980 p) (ec7940_1180_1_396 ec7940_1180_1_737) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_741 p) (nat_lit 0) ec7940_1180_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_1180_1_994 p)) (ec7940_1180_1_991 p (nat_lit 1) (ec7940_1180_1_741 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1180_1_1129 p)) (nat_lit 0) ((by decide +kernel)) (ec7940_1180_1_1000 p ec7940_1180_1_393 ec7940_1180_1_737 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_1180_1_994 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_652 p) (nat_lit 0) ec7940_1180_1_305 (ec7940_1180_1_999 p) (ec7940_1180_1_992 p ec7940_1180_1_32 (ec7940_1180_1_652 p) (ec7940_1180_1_770 p) (ec7940_1180_1_1095 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1180_1_621 p)).1) (ec7940_1180_1_1000 p ec7940_1180_1_411 ec7940_1180_1_609 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_994 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_139 (nat_lit 0) ec7940_1180_1_371 (ec7940_1180_1_999 p) (ec7940_1180_1_992 p ec7940_1180_1_69 ec7940_1180_1_139 (ec7940_1180_1_953 p) (ec7940_1180_1_988 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_1180_1_86 ec7940_1180_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec7940_1180_1_139 ec7940_1180_1_86 ec7940_1180_1_496))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_1180_1_994 p) (ec7940_1180_1_719 p) (ec7940_1180_1_741 p) ec7940_1180_1_503 ec7940_1180_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_1180_1_994 p) (ec7940_1180_1_652 p) ec7940_1180_1_139 ec7940_1180_1_283 ec7940_1180_1_370 (ec7940_1180_1_991 p ec7940_1180_1_32 (ec7940_1180_1_652 p) (ec7940_1180_1_770 p) (ec7940_1180_1_1095 p)) (ec7940_1180_1_991 p ec7940_1180_1_69 ec7940_1180_1_139 (ec7940_1180_1_953 p) (ec7940_1180_1_988 p))) (ec7940_1180_1_992 p (nat_lit 1) (ec7940_1180_1_741 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec7940_1180_1_1129 p)) (ec7940_1180_1_678 p))))) (ec7940_1180_1_1482 p)

private theorem ec7940_1180_1_1487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1119 ec7940_1180_1_1165) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1119 ec7940_1180_1_1165 Bool.false Bool.false (ec7940_1180_1_1485 p)

private theorem ec7940_1180_1_1488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_987 ec7940_1180_1_1031) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1437 p (ec7940_1180_1_1442 p)

private theorem ec7940_1180_1_1489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_1110 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_1081 ec7940_1180_1_1110) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_1081 ec7940_1180_1_1110 Bool.true Bool.false (ec7940_1180_1_1488 p)

private theorem ec7940_1180_1_1490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_1040 ec7940_1180_1_1057) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1433 p (ec7940_1180_1_1445 p)

private theorem ec7940_1180_1_1491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_841 ec7940_1180_1_908) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1426 p (ec7940_1180_1_1486 p)

private theorem ec7940_1180_1_1492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1041 ec7940_1180_1_1046) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1462 p (ec7940_1180_1_1451 p)

private theorem ec7940_1180_1_1493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.mul (Nat.succ (nat_lit 1638399)) ec7940_1180_1_1017) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1157 p ec7940_1180_1_1017 Bool.false (nat_lit 1638399) (ec7940_1180_1_1491 p)

private theorem ec7940_1180_1_1494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1048 ec7940_1180_1_1035) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1457 p (ec7940_1180_1_1471 p)

private theorem ec7940_1180_1_1495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1099 ec7940_1180_1_1108) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1099 ec7940_1180_1_1108 Bool.true Bool.false (ec7940_1180_1_1494 p)

private theorem ec7940_1180_1_1496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1026 ec7940_1180_1_1019) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1428 p (ec7940_1180_1_1493 p)

private theorem ec7940_1180_1_1497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_1081 ec7940_1180_1_1110) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1489 p (ec7940_1180_1_1490 p)

private theorem ec7940_1180_1_1498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) ec7940_1180_1_1172 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1131 p) (Nat.add ec7940_1180_1_1161 ec7940_1180_1_1172) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1139 p ec7940_1180_1_1161 ec7940_1180_1_1172 Bool.true Bool.true (ec7940_1180_1_1497 p)

private theorem ec7940_1180_1_1499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1036 ec7940_1180_1_1086) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1406 p (ec7940_1180_1_1496 p)

private theorem ec7940_1180_1_1500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1085 ec7940_1180_1_1121) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1441 p (ec7940_1180_1_1499 p)

private theorem ec7940_1180_1_1501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1099 ec7940_1180_1_1108) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1495 p (ec7940_1180_1_1492 p)

private theorem ec7940_1180_1_1502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) ec7940_1180_1_1175 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1164 ec7940_1180_1_1175) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1160 p ec7940_1180_1_1164 ec7940_1180_1_1175 Bool.true Bool.false (ec7940_1180_1_1501 p)

private theorem ec7940_1180_1_1503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1119 ec7940_1180_1_1165) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1487 p (ec7940_1180_1_1500 p)

private theorem ec7940_1180_1_1504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_1180_1_1151 p) (Nat.add ec7940_1180_1_1164 ec7940_1180_1_1175) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1502 p (ec7940_1180_1_1503 p)

private theorem ec7940_1180_1_1505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (ec7940_1180_1_749 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1180_1_87 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_1309 p (ec7940_1180_1_1504 p)

private theorem ec7940_1180_1_1506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1180_1_950 p) (ec7940_1180_1_489 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_489 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_950 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1180_1_950 p) (ec7940_1180_1_489 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec7940_1180_1_489 p) (ec7940_1180_1_950 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec7940_1180_1_950 p) (ec7940_1180_1_489 p) h) (ec7940_1180_1_493 p).1

private theorem ec7940_1180_1_1507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1180_1_950 p) (ec7940_1180_1_489 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_936 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1180_1_950 p) (ec7940_1180_1_489 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_937 p) (ec7940_1180_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_952 p) (ec7940_1180_1_937 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_526 p) (ec7940_1180_1_952 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_1180_1_472 p) (ec7940_1180_1_526 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec7940_1180_1_87 p) ec7940_1180_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_1180_1_526 p) (ec7940_1180_1_472 p) (ec7940_1180_1_501 p))) (ec7940_1180_1_1506 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1180_1_952 p) (ec7940_1180_1_937 p) (ec7940_1180_1_1075 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_1180_1_937 p) (ec7940_1180_1_936 p) (ec7940_1180_1_901 p))

private theorem ec7940_1180_1_1508_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1180_1_950 p) (ec7940_1180_1_489 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@LinearOrder.toPartialOrder Real Real.linearOrder))) (ec7940_1180_1_950 p) (ec7940_1180_1_489 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p) (Nat.add ec7940_1180_1_1161 ec7940_1180_1_1172) (ec7940_1180_1_1498 p (ec7940_1180_1_1484 p (ec7940_1180_1_1139 p ec7940_1180_1_1087 ec7940_1180_1_1072 Bool.false Bool.true (ec7940_1180_1_1139 p ec7940_1180_1_1037 ec7940_1180_1_1011 Bool.false Bool.false (ec7940_1180_1_1136 p ec7940_1180_1_1034 Bool.false (nat_lit 3199) (ec7940_1180_1_1211 p ((ec7940_1180_1_929 p).2.2.2.2.2.1 (ec7940_1180_1_1507 p h)))) (ec7940_1180_1_1435 p)) (ec7940_1180_1_1139 p ec7940_1180_1_969 ec7940_1180_1_1014 Bool.true Bool.false (ec7940_1180_1_1136 p ec7940_1180_1_965 Bool.true (nat_lit 3199) (ec7940_1180_1_1247 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec7940_1180_1_472 p) (ec7940_1180_1_936 p) ((ec7940_1180_1_426 p).1 (ec7940_1180_1_1170 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p) (Nat.add ec7940_1180_1_837 ec7940_1180_1_847) (ec7940_1180_1_472 p) (ec7940_1180_1_936 p) (ec7940_1180_1_335 ec7940_1180_1_54) (ec7940_1180_1_334 ec7940_1180_1_191) (ec7940_1180_1_1101 p ec7940_1180_1_54 (ec7940_1180_1_472 p) (ec7940_1180_1_1007 p) (ec7940_1180_1_1176 p)) (ec7940_1180_1_1103 p ec7940_1180_1_191 (ec7940_1180_1_936 p) (ec7940_1180_1_1074 p) (ec7940_1180_1_1102 p)) (nat_lit 0) ((by decide +kernel)) (ec7940_1180_1_1243 p (ec7940_1180_1_1105 p ec7940_1180_1_658 ec7940_1180_1_558 Bool.false Bool.true (ec7940_1180_1_1106 p (ec7940_1180_1_937 p) (ec7940_1180_1_936 p) ec7940_1180_1_441 ec7940_1180_1_467 (ec7940_1180_1_1103 p ec7940_1180_1_118 (ec7940_1180_1_937 p) (ec7940_1180_1_1029 p) (ec7940_1180_1_1174 p)) (ec7940_1180_1_1101 p ec7940_1180_1_191 (ec7940_1180_1_936 p) (ec7940_1180_1_1074 p) (ec7940_1180_1_1102 p)) (ec7940_1180_1_901 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_1180_1_1100 p) (ec7940_1180_1_526 p) (ec7940_1180_1_952 p) ec7940_1180_1_421 ec7940_1180_1_353 (ec7940_1180_1_1103 p ec7940_1180_1_29 (ec7940_1180_1_526 p) (ec7940_1180_1_967 p) (ec7940_1180_1_1180 p)) (ec7940_1180_1_1101 p (nat_lit 1) (ec7940_1180_1_952 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_1180_1_1181 p)) (ec7940_1180_1_1506 p h)))))))) (ec7940_1180_1_1136 p ec7940_1180_1_1012 Bool.false (nat_lit 3199) (ec7940_1180_1_1373 p (ec7940_1180_1_67 (nat_lit 2) (ec7940_1180_1_749 p) (ec7940_1180_1_87 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_1180_1_749 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1180_1_749 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec7940_1180_1_936 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec7940_1180_1_929 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_1180_1_540 p)).1) (ec7940_1180_1_1507 p h))) (ec7940_1180_1_1505 p)))))))) ((by decide +kernel))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1180_1_1508_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1180_1_1508_q846_oai
