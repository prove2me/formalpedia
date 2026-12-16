-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.width_le_Q_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:41:31.849202+00:00
-- url     : https://prove2.me/submissions/7ef0841a-f105-4aac-99eb-c1706985364f

import Lean
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem weak_mul {x y : ℝ} (hy : 1 ≤ y) :
    L b (x * y) ≤ L b x + L b y := by
  by_cases e : x = 0
  · have := L_le (b := b) zero_lt_one hy
    rw [e, zero_mul]
    rw [log_one_rule] at this
    exact le_add_of_nonneg_right this
  · exact (L_mul e (zero_lt_one.trans_le hy).ne').le

theorem weak_mul_rules (b : Bool) (x y : ℝ) :
    (1 ≤ y → L b (x * y) ≤ L b x +ₗ L b y) ∧
    (1 ≤ x → L b (x * y) ≤ L b x +ₗ L b y) :=
  ⟨weak_mul, fun h => by rw [RealTerm.add, add_comm, mul_comm]; exact weak_mul h⟩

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
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

variable (p : Params)

private theorem ec53995_1246_1_15 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_1246_1_11) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_1246_1_11 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_1246_1_11

private theorem ec53995_1246_1_32 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_1246_1_11) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_1246_1_11 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_1246_1_63 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1246_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49

private theorem ec53995_1246_1_65 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 ec53995_1246_1_14 ec53995_1246_1_49 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49

private theorem ec53995_1246_1_68 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1246_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49

private theorem ec53995_1246_1_111 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 ec53995_1246_1_1 ec53995_1246_1_34 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 ec53995_1246_1_1 ec53995_1246_1_26 ec53995_1246_1_34 ec53995_1246_1_65

private theorem ec53995_1246_1_140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170080551252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170080551252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170080551252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1246_1_52 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_141 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170080551252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170080551252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170080551252) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_52 (ec53995_1246_1_138 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170080551252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170080551252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170080551252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_1246_1_52 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)

private theorem ec53995_1246_1_145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_1246_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_1246_1_142 p)

private theorem ec53995_1246_1_154 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_26 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_1246_1_14 ec53995_1246_1_49 (Nat.add ec53995_1246_1_36 ec53995_1246_1_40) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_26 (nat_lit 0) (ec53995_1246_1_18 ec53995_1246_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_1246_1_67) (ec53995_1246_1_63 ec53995_1246_1_1 ec53995_1246_1_26 ec53995_1246_1_34 ec53995_1246_1_65) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_1246_1_67 ec53995_1246_1_36 ec53995_1246_1_40 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_1246_1_67 ec53995_1246_1_27 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_1246_1_67 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_1246_1_17 (nat_lit 0) ec53995_1246_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_1246_1_67) (ec53995_1246_1_68 (nat_lit 1) ec53995_1246_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1246_1_111) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_1246_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_1246_1_17) ec53995_1246_1_26 ec53995_1246_1_30 ec53995_1246_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_1246_1_67 ec53995_1246_1_17 ec53995_1246_1_22 (nat_lit 1000000) (ec53995_1246_1_63 (nat_lit 1) ec53995_1246_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_1246_1_111)) (ec53995_1246_1_68 ec53995_1246_1_1 ec53995_1246_1_26 ec53995_1246_1_34 ec53995_1246_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_1246_1_26 ec53995_1246_1_17 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_1246_1_15)))

private theorem ec53995_1246_1_155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_47 (ec53995_1246_1_136 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_47 (ec53995_1246_1_44 p) (ec53995_1246_1_136 p) (ec53995_1246_1_143 p)

private theorem ec53995_1246_1_156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_43 (ec53995_1246_1_133 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_43 (ec53995_1246_1_51 p) (ec53995_1246_1_133 p) (ec53995_1246_1_155 p)

private theorem ec53995_1246_1_157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_41 (ec53995_1246_1_132 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p)

private theorem ec53995_1246_1_158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_39 (ec53995_1246_1_130 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p)

private theorem ec53995_1246_1_159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_38 (ec53995_1246_1_127 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p)

private theorem ec53995_1246_1_160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_37 (ec53995_1246_1_123 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_37 ec53995_1246_1_7 (ec53995_1246_1_123 p) (ec53995_1246_1_159 p)

private theorem ec53995_1246_1_161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1246_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_1246_1_52 ec53995_1246_1_33) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_140 p ec53995_1246_1_33 ec53995_1246_1_42 (ec53995_1246_1_116 p) (ec53995_1246_1_160 p)

private theorem ec53995_1246_1_162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_33 (ec53995_1246_1_116 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_33 ec53995_1246_1_42 (ec53995_1246_1_116 p) (ec53995_1246_1_160 p)

private theorem ec53995_1246_1_163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170080551252) ec53995_1246_1_52 (ec53995_1246_1_138 p) ec53995_1246_1_29 (ec53995_1246_1_103 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_141 p ec53995_1246_1_29 (ec53995_1246_1_23 p) (ec53995_1246_1_103 p) (ec53995_1246_1_162 p)

private theorem ec53995_1246_1_169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec53995_1246_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_1246_1_16 ec53995_1246_1_5) ec53995_1246_1_7 ec53995_1246_1_112 ec53995_1246_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_1246_1_142 p) ec53995_1246_1_16 ec53995_1246_1_5 ec53995_1246_1_83 ec53995_1246_1_85 (ec53995_1246_1_146 p ec53995_1246_1_6 ec53995_1246_1_81 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p))) (ec53995_1246_1_140 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p))) (ec53995_1246_1_144 p ec53995_1246_1_37 ec53995_1246_1_7 (ec53995_1246_1_123 p) (ec53995_1246_1_159 p))

private theorem ec53995_1246_1_170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_112 ec53995_1246_1_80) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_169 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec53995_1246_1_171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_70 ec53995_1246_1_74) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_148 p ec53995_1246_1_31 (ec53995_1246_1_23 p) ec53995_1246_1_70 ec53995_1246_1_74 (ec53995_1246_1_140 p ec53995_1246_1_20 ec53995_1246_1_31 (ec53995_1246_1_94 p) (ec53995_1246_1_163 p)) (ec53995_1246_1_144 p ec53995_1246_1_29 (ec53995_1246_1_23 p) (ec53995_1246_1_103 p) (ec53995_1246_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_1246_1_26 (ec53995_1246_1_13 p) (ec53995_1246_1_32 p) ec53995_1246_1_154)

private theorem ec53995_1246_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.mul (Nat.succ (nat_lit 838860543)) ec53995_1246_1_99) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_147 p ec53995_1246_1_99 Bool.false (nat_lit 838860543) (ec53995_1246_1_171 p)

private theorem ec53995_1246_1_188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_110 ec53995_1246_1_117) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_110 ec53995_1246_1_117 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_108 Bool.false (nat_lit 5033163263) (ec53995_1246_1_149 p ec53995_1246_1_42 ec53995_1246_1_6 ec53995_1246_1_76 ec53995_1246_1_82 (ec53995_1246_1_161 p) (ec53995_1246_1_144 p ec53995_1246_1_38 ec53995_1246_1_6 (ec53995_1246_1_127 p) (ec53995_1246_1_158 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53995_1246_1_147 p ec53995_1246_1_115 Bool.false (nat_lit 838860543) (ec53995_1246_1_149 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53995_1246_1_8) ec53995_1246_1_5 ec53995_1246_1_88 ec53995_1246_1_84 (ec53995_1246_1_146 p ec53995_1246_1_8 ec53995_1246_1_86 (nat_lit 6) (ec53995_1246_1_140 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (ec53995_1246_1_144 p ec53995_1246_1_39 ec53995_1246_1_5 (ec53995_1246_1_130 p) (ec53995_1246_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))))

private theorem ec53995_1246_1_191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_1246_1_142 p) (Nat.add ec53995_1246_1_114 ec53995_1246_1_101) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_1246_1_145 p ec53995_1246_1_114 ec53995_1246_1_101 Bool.false Bool.false (ec53995_1246_1_147 p ec53995_1246_1_113 Bool.false (nat_lit 19660793) (ec53995_1246_1_148 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_1246_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53995_1246_1_8) ec53995_1246_1_78 ec53995_1246_1_90 (ec53995_1246_1_146 p ec53995_1246_1_42 ec53995_1246_1_76 (nat_lit 594) (ec53995_1246_1_161 p)) (ec53995_1246_1_150 p ec53995_1246_1_8 ec53995_1246_1_87 (nat_lit 256) (ec53995_1246_1_144 p ec53995_1246_1_41 ec53995_1246_1_8 (ec53995_1246_1_132 p) (ec53995_1246_1_156 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)) (ec53995_1246_1_175 p)

variable (η : ℝ) {C : Type}

variable {η}

variable (η)

variable {η}

private theorem ec53995_4838_1_8 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

private theorem ec53995_4838_1_11 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).1.2

private theorem ec53995_4838_1_23 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec53995_4838_1_32 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4838_1_23 p).1

private theorem ec53995_4838_1_50 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec53995_4838_1_68 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec53995_4838_1_50 (nat_lit 2)

private theorem ec53995_4838_1_69 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_4838_1_52) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_4838_1_52 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4838_1_52

private theorem ec53995_4838_1_75 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4838_1_39 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4838_1_39 p)

private theorem ec53995_4838_1_81 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4838_1_58 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4838_1_58 p)

private theorem ec53995_4838_1_82 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53995_4838_1_39 p)

private theorem ec53995_4838_1_84 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y a b c : Real), @Eq Real (ec53995_4838_1_58 p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4838_1_58 p)

private theorem ec53995_4838_1_85 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) n)) (@LT.lt Real Real.instLT (ec53995_4838_1_39 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) n)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53995_4838_1_39 p)

private theorem ec53995_4838_1_87 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53995_4838_1_39 p)

private theorem ec53995_4838_1_89 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_4838_1_39 p))) (ec53995_4838_1_39 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_4838_1_39 p)).2

private theorem ec53995_4838_1_114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_39 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_39 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_39 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_39 p) → @LE.le Real Real.instLE (ec53995_4838_1_39 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_4838_1_39 p)

private theorem ec53995_4838_1_129 :
    ∀ (η b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53995_4838_1_73 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η ec53995_4838_1_73) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η c) :=
  fun (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL η ec53995_4838_1_73

private theorem ec53995_4838_1_137 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec53995_4838_1_146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LT.lt Real Real.instLT (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT η (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT η (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE η (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE η (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE η (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LE.le Real Real.instLE (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false η) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_58 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false η) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_58 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false η (ec53995_4838_1_58 p)

private theorem ec53995_4838_1_147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (ec53995_4838_1_11 p).1

private theorem ec53995_4838_1_151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4838_1_99) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec53995_4838_1_99

private theorem ec53995_4838_1_158 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4838_1_99) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec53995_4838_1_99 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec53995_4838_1_99

private theorem ec53995_4838_1_159 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4838_1_99) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec53995_4838_1_99

private theorem ec53995_4838_1_180 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4838_1_99), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 s ec53995_4838_1_99 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec53995_4838_1_99

private theorem ec53995_4838_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53995_4838_1_99) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec53995_4838_1_99

private theorem ec53995_4838_1_187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE η (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE η (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE η (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LE.le Real Real.instLE (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false η) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_58 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false η) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_58 p)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ (ec53995_4838_1_146 p η).2.2.2.2

private theorem ec53995_4838_1_202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_4838_1_52) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_4838_1_52 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).1.1

private theorem ec53995_4838_1_243 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec53995_4838_1_245 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec53995_4838_1_282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_281 p η) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_281 p η) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53995_4838_1_281 p η)

private theorem ec53995_4838_1_283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η y a b c : Real), @Eq Real (ec53995_4838_1_281 p η) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_281 p η) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4838_1_281 p η)

private theorem ec53995_4838_1_302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_58 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) ↦ (ec53995_4838_1_187 p η).1 hη (ec53995_4838_1_8 p).1

private theorem ec53995_4838_1_310 :
    ∀ (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53995_4838_1_286 η)) (ec53995_4838_1_286 η) :=
  fun (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53995_4838_1_286 η)

private theorem ec53995_4838_1_311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_39 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) ec53995_4838_1_37)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) ec53995_4838_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4838_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_39 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_39 p) → @LE.le Real Real.instLE (ec53995_4838_1_39 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) ec53995_4838_1_37) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4838_1_114 p ec53995_4838_1_37 ((by decide +kernel))).2

private theorem ec53995_4838_1_312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_39 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) ec53995_4838_1_51)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) ec53995_4838_1_51)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4838_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_39 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_39 p) → @LE.le Real Real.instLE (ec53995_4838_1_39 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) ec53995_4838_1_51) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4838_1_114 p ec53995_4838_1_51 ((by decide +kernel))).2

private theorem ec53995_4838_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) ec53995_4838_1_51)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4838_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_39 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4838_1_312 p).2.1

private theorem ec53995_4838_1_315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) ec53995_4838_1_47)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4838_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_39 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4838_1_114 p ec53995_4838_1_47 ((by decide +kernel))).2.2.1

private theorem ec53995_4838_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4838_1_322 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_322 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4838_1_322 p)

private theorem ec53995_4838_1_336 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4838_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53995_4838_1_132 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_4838_1_69

private theorem ec53995_4838_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_286 η) b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) (ec53995_4838_1_286 η)) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_87 p (ec53995_4838_1_286 η)

private theorem ec53995_4838_1_381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53995_4838_1_373 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_4838_1_373 p))) (ec53995_4838_1_373 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_4838_1_373 p)

private theorem ec53995_4838_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53995_4838_1_373 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4838_1_381 p).1

private theorem ec53995_4838_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53995_4838_1_373 p))) (ec53995_4838_1_373 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4838_1_381 p).2

private theorem ec53995_4838_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_375 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LT.lt Real Real.instLT (ec53995_4838_1_375 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_375 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4838_1_375 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_375 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LE.le Real Real.instLE (ec53995_4838_1_375 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_375 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4838_1_375 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_58 p) → @LE.le Real Real.instLE (ec53995_4838_1_58 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4838_1_375 p) → @LE.le Real Real.instLE (ec53995_4838_1_375 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_375 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_375 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_375 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4838_1_58 p) (ec53995_4838_1_375 p)

private theorem ec53995_4838_1_496 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410

private theorem ec53995_4838_1_507 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410 ec53995_4838_1_38 ec53995_4838_1_410 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410

private theorem ec53995_4838_1_512 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410

private theorem ec53995_4838_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_539 p η) (ec53995_4838_1_539 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4838_1_539 p η)

private theorem ec53995_4838_1_589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_373 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53995_4838_1_373 p)).2.1 (ec53995_4838_1_85 p ec53995_4838_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 25))).1

private theorem ec53995_4838_1_595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4838_1_588 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_588 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53995_4838_1_588 p)

private theorem ec53995_4838_1_600 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492

private theorem ec53995_4838_1_602 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492

private theorem ec53995_4838_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492

private theorem ec53995_4838_1_605 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492 ec53995_4838_1_91 ec53995_4838_1_492 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492

private theorem ec53995_4838_1_606 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_601 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_601 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4838_1_601

private theorem ec53995_4838_1_608 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_601 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_601 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4838_1_601

private theorem ec53995_4838_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_599 p η) (ec53995_4838_1_599 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4838_1_599 p η)

private theorem ec53995_4838_1_613 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_601 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_601 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4838_1_601

private theorem ec53995_4838_1_627 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578

private theorem ec53995_4838_1_628 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578

private theorem ec53995_4838_1_629 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578 ec53995_4838_1_59 ec53995_4838_1_578 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578

private theorem ec53995_4838_1_633 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_631 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_631 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4838_1_631

private theorem ec53995_4838_1_639 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_631 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_631 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4838_1_631

private theorem ec53995_4838_1_642 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 ec53995_4838_1_574 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 ec53995_4838_1_574) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_99 d) :=
  ec53995_4838_1_159 ec53995_4838_1_574

private theorem ec53995_4838_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_571 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_181 (ec53995_4838_1_571 p)

private theorem ec53995_4838_1_644 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 ec53995_4838_1_574 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 ec53995_4838_1_574) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_99 d) :=
  ec53995_4838_1_151 ec53995_4838_1_574

private theorem ec53995_4838_1_645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_571 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_99 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_151 (ec53995_4838_1_571 p)

private theorem ec53995_4838_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_571 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_99 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_159 (ec53995_4838_1_571 p)

private theorem ec53995_4838_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_571 p) ec53995_4838_1_99 (ec53995_4838_1_571 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_180 (ec53995_4838_1_571 p)

private theorem ec53995_4838_1_649 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 ec53995_4838_1_574 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 ec53995_4838_1_574 d t :=
  ec53995_4838_1_181 ec53995_4838_1_574

private theorem ec53995_4838_1_651 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 ec53995_4838_1_574 ec53995_4838_1_99 ec53995_4838_1_574 :=
  ec53995_4838_1_180 ec53995_4838_1_574

private theorem ec53995_4838_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_650 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_650 p)

private theorem ec53995_4838_1_658 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4838_1_641

private theorem ec53995_4838_1_661 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_641 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4838_1_641

private theorem ec53995_4838_1_663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_650 p)

private theorem ec53995_4838_1_664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p) ec53995_4838_1_56 (ec53995_4838_1_610 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p)

private theorem ec53995_4838_1_666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_56 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p)

private theorem ec53995_4838_1_668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_56 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p)

private theorem ec53995_4838_1_674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_603 p) ec53995_4838_1_99 (ec53995_4838_1_603 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_180 (ec53995_4838_1_603 p)

private theorem ec53995_4838_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_603 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_603 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_99 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_151 (ec53995_4838_1_603 p)

private theorem ec53995_4838_1_681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_603 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_603 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_181 (ec53995_4838_1_603 p)

private theorem ec53995_4838_1_682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_603 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_603 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_99 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_159 (ec53995_4838_1_603 p)

private theorem ec53995_4838_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_672 p)

private theorem ec53995_4838_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_672 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_672 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_672 p)

private theorem ec53995_4838_1_717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) ec53995_4838_1_73) (ec53995_4838_1_286 η)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_286 η)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53995_4838_1_58 p) ec53995_4838_1_73 (ec53995_4838_1_286 η) (ec53995_4838_1_286 η) (ec53995_4838_1_310 η)

private theorem ec53995_4838_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_286 η) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) ec53995_4838_1_73)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_286 η)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53995_4838_1_58 p) (ec53995_4838_1_286 η) ec53995_4838_1_73 (ec53995_4838_1_286 η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53995_4838_1_286 η))

private theorem ec53995_4838_1_720 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630

private theorem ec53995_4838_1_721 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630 ec53995_4838_1_175 ec53995_4838_1_630 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630

private theorem ec53995_4838_1_723 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630

private theorem ec53995_4838_1_725 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630

private theorem ec53995_4838_1_727 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_722 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_722 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_722 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4838_1_722

private theorem ec53995_4838_1_728 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_722 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_722 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4838_1_722

private theorem ec53995_4838_1_730 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_722 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4838_1_722

private theorem ec53995_4838_1_731 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_722 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_722 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4838_1_722

private theorem ec53995_4838_1_732 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4838_1_722

private theorem ec53995_4838_1_734 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670

private theorem ec53995_4838_1_735 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665

private theorem ec53995_4838_1_737 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665 ec53995_4838_1_106 ec53995_4838_1_665 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665

private theorem ec53995_4838_1_738 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670 ec53995_4838_1_113 ec53995_4838_1_670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670

private theorem ec53995_4838_1_740 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670

private theorem ec53995_4838_1_741 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670

private theorem ec53995_4838_1_742 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665

private theorem ec53995_4838_1_744 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665

private theorem ec53995_4838_1_746 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_743 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_743 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4838_1_743

private theorem ec53995_4838_1_747 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_743 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_743 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4838_1_743

private theorem ec53995_4838_1_748 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_733 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_733 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53995_4838_1_733

private theorem ec53995_4838_1_750 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_733 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_733 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4838_1_733

private theorem ec53995_4838_1_751 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_743 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_743 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4838_1_743

private theorem ec53995_4838_1_765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) ec53995_4838_1_92 (ec53995_4838_1_706 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)

private theorem ec53995_4838_1_766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)

private theorem ec53995_4838_1_767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_92 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)

private theorem ec53995_4838_1_769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_92 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)

private theorem ec53995_4838_1_771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_768 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4838_1_768 p η)

private theorem ec53995_4838_1_772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p)

private theorem ec53995_4838_1_774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_768 p η)

private theorem ec53995_4838_1_775 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_110 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p)

private theorem ec53995_4838_1_777 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p) ec53995_4838_1_110 (ec53995_4838_1_713 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p)

private theorem ec53995_4838_1_779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_110 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p)

private theorem ec53995_4838_1_780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_768 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_768 p η) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_768 p η) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53995_4838_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_770 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_770 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_770 p)

private theorem ec53995_4838_1_784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_770 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_770 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_770 p)

private theorem ec53995_4838_1_786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_770 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_770 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_770 p)

private theorem ec53995_4838_1_831 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4838_1_73) ec53995_4838_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53995_4838_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4838_1_73)) (Nat.mul n ec53995_4838_1_227) :=
  ec53995_4838_1_732 ec53995_4838_1_73 ec53995_4838_1_227

private theorem ec53995_4838_1_855 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p)

private theorem ec53995_4838_1_861 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410 ec53995_4838_1_1 ec53995_4838_1_194 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410 ec53995_4838_1_1 ec53995_4838_1_132 ec53995_4838_1_194 ec53995_4838_1_507

private theorem ec53995_4838_1_880 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p)

private theorem ec53995_4838_1_883 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_155 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p)

private theorem ec53995_4838_1_885 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3856920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3856920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3856920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_155 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p)

private theorem ec53995_4838_1_886 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p) ec53995_4838_1_155 (ec53995_4838_1_863 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p)

private theorem ec53995_4838_1_889 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_884 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_884 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_884 p)

private theorem ec53995_4838_1_891 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_884 p)

private theorem ec53995_4838_1_892 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_884 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_884 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_884 p)

private theorem ec53995_4838_1_894 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_884 p)

private theorem ec53995_4838_1_895 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_884 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_884 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_884 p)

private theorem ec53995_4838_1_898 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η ec53995_4838_1_73) (ec53995_4838_1_488 p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) η (ec53995_4838_1_488 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_129 η (ec53995_4838_1_488 p) (ec53995_4838_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53995_4838_1_488 p))

private theorem ec53995_4838_1_909 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492 ec53995_4838_1_49 ec53995_4838_1_348 :=
  ec53995_4838_1_602 ec53995_4838_1_49 ec53995_4838_1_36 ec53995_4838_1_348 ec53995_4838_1_605

private theorem ec53995_4838_1_925 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578 ec53995_4838_1_29 ec53995_4838_1_213 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578 ec53995_4838_1_29 ec53995_4838_1_363 ec53995_4838_1_213 ec53995_4838_1_629

private theorem ec53995_4838_1_930 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_571 p) ec53995_4838_1_57 (ec53995_4838_1_385 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_643 p ec53995_4838_1_57 (ec53995_4838_1_94 p) (ec53995_4838_1_385 p) (ec53995_4838_1_648 p)

private theorem ec53995_4838_1_931 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 ec53995_4838_1_574 ec53995_4838_1_57 ec53995_4838_1_353 :=
  ec53995_4838_1_649 ec53995_4838_1_57 ec53995_4838_1_188 ec53995_4838_1_353 ec53995_4838_1_651

private theorem ec53995_4838_1_932 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) η) (ec53995_4838_1_436 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4838_1_39 p) η (ec53995_4838_1_330 p) (ec53995_4838_1_286 η) (ec53995_4838_1_436 p η) (ec53995_4838_1_75 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (ec53995_4838_1_87 p ec53995_4838_1_73 (ec53995_4838_1_286 η) (ec53995_4838_1_286 η) (ec53995_4838_1_310 η))

private theorem ec53995_4838_1_944 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p) ec53995_4838_1_18 (ec53995_4838_1_478 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p) ec53995_4838_1_18 (ec53995_4838_1_112 p) (ec53995_4838_1_478 p) (ec53995_4838_1_664 p)

private theorem ec53995_4838_1_946 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_603 p) ec53995_4838_1_57 ec53995_4838_1_440 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_681 p ec53995_4838_1_57 (ec53995_4838_1_94 p) ec53995_4838_1_440 (ec53995_4838_1_674 p)

private theorem ec53995_4838_1_961 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630 ec53995_4838_1_100 ec53995_4838_1_493 :=
  ec53995_4838_1_723 ec53995_4838_1_100 ec53995_4838_1_33 ec53995_4838_1_493 ec53995_4838_1_721

private theorem ec53995_4838_1_966 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670 ec53995_4838_1_64 ec53995_4838_1_568 :=
  ec53995_4838_1_740 ec53995_4838_1_64 ec53995_4838_1_36 ec53995_4838_1_568 ec53995_4838_1_738

private theorem ec53995_4838_1_967 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665 ec53995_4838_1_55 ec53995_4838_1_577 :=
  ec53995_4838_1_735 ec53995_4838_1_55 ec53995_4838_1_33 ec53995_4838_1_577 ec53995_4838_1_737

private theorem ec53995_4838_1_971 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492 ec53995_4838_1_21 ec53995_4838_1_210 :=
  ec53995_4838_1_602 ec53995_4838_1_21 ec53995_4838_1_35 ec53995_4838_1_210 ec53995_4838_1_909

private theorem ec53995_4838_1_977 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) ec53995_4838_1_41 (ec53995_4838_1_405 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_766 p η ec53995_4838_1_41 (ec53995_4838_1_375 p) (ec53995_4838_1_405 p η) (ec53995_4838_1_765 p η)

private theorem ec53995_4838_1_979 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p) ec53995_4838_1_60 (ec53995_4838_1_382 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_772 p ec53995_4838_1_60 (ec53995_4838_1_408 p) (ec53995_4838_1_382 p) (ec53995_4838_1_777 p)

private theorem ec53995_4838_1_985 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 ec53995_4838_1_574 ec53995_4838_1_22 ec53995_4838_1_225 :=
  ec53995_4838_1_649 ec53995_4838_1_22 ec53995_4838_1_34 ec53995_4838_1_225 ec53995_4838_1_931

private theorem ec53995_4838_1_987 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_571 p) ec53995_4838_1_22 ec53995_4838_1_225 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_643 p ec53995_4838_1_22 (ec53995_4838_1_112 p) ec53995_4838_1_225 (ec53995_4838_1_930 p)

private theorem ec53995_4838_1_1000 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53995_4838_1_99 (ec53995_4838_1_603 p) ec53995_4838_1_22 ec53995_4838_1_225 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_681 p ec53995_4838_1_22 ec53995_4838_1_188 ec53995_4838_1_225 (ec53995_4838_1_946 p)

private theorem ec53995_4838_1_1004 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_539 p η) (ec53995_4838_1_570 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist η (ec53995_4838_1_438 p) (ec53995_4838_1_480 p) (ec53995_4838_1_539 p η) (ec53995_4838_1_570 p η) (ec53995_4838_1_561 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4838_1_570 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53995_4838_1_288 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))

private theorem ec53995_4838_1_1015 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)

private theorem ec53995_4838_1_1016 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_359 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)

private theorem ec53995_4838_1_1018 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63573772) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63573772) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63573772) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_359 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)

private theorem ec53995_4838_1_1019 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_359 (ec53995_4838_1_1002 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)

private theorem ec53995_4838_1_1020 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630 ec53995_4838_1_40 ec53995_4838_1_355 :=
  ec53995_4838_1_723 ec53995_4838_1_40 ec53995_4838_1_35 ec53995_4838_1_355 ec53995_4838_1_961

private theorem ec53995_4838_1_1021 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_1017 p)

private theorem ec53995_4838_1_1022 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_1017 p)

private theorem ec53995_4838_1_1023 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_1017 p)

private theorem ec53995_4838_1_1024 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_1017 p)

private theorem ec53995_4838_1_1025 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_1017 p)

private theorem ec53995_4838_1_1026 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_1017 p)

private theorem ec53995_4838_1_1027 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4838_1_1017 p)

private theorem ec53995_4838_1_1031 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670 ec53995_4838_1_14 ec53995_4838_1_196 :=
  ec53995_4838_1_740 ec53995_4838_1_14 ec53995_4838_1_363 ec53995_4838_1_196 ec53995_4838_1_966

private theorem ec53995_4838_1_1032 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665 ec53995_4838_1_27 ec53995_4838_1_204 :=
  ec53995_4838_1_735 ec53995_4838_1_27 ec53995_4838_1_363 ec53995_4838_1_204 ec53995_4838_1_967

private theorem ec53995_4838_1_1037 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) ec53995_4838_1_12 (ec53995_4838_1_333 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_766 p η ec53995_4838_1_12 η (ec53995_4838_1_333 p η) (ec53995_4838_1_977 p η)

private theorem ec53995_4838_1_1038 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p) ec53995_4838_1_20 ec53995_4838_1_224 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_772 p ec53995_4838_1_20 (ec53995_4838_1_112 p) ec53995_4838_1_224 (ec53995_4838_1_979 p)

private theorem ec53995_4838_1_1042 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_599 p η) (ec53995_4838_1_451 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_282 p η (ec53995_4838_1_350 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53995_4838_1_58 p)) (ec53995_4838_1_599 p η) (ec53995_4838_1_451 p η) (ec53995_4838_1_611 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53995_4838_1_281 p η) (nat_lit 2) (ec53995_4838_1_58 p) (ec53995_4838_1_418 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4838_1_418 p η))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53995_4838_1_350 p) (ec53995_4838_1_58 p) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53995_4838_1_120 (ec53995_4838_1_58 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4838_1_44)))

private theorem ec53995_4838_1_1043 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p) ec53995_4838_1_102 ec53995_4838_1_702 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_880 p ec53995_4838_1_102 (ec53995_4838_1_408 p) ec53995_4838_1_702 (ec53995_4838_1_886 p)

private theorem ec53995_4838_1_1047 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) ec53995_4838_1_363 ec53995_4838_1_477 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1017 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4838_1_363) (Nat.mul n ec53995_4838_1_477) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1022 p ec53995_4838_1_363 ec53995_4838_1_477

private theorem ec53995_4838_1_1054 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_360 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)

private theorem ec53995_4838_1_1055 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)

private theorem ec53995_4838_1_1056 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45288601375364320854026000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45288601375364320854026000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45288601375364320854026000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_360 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)

private theorem ec53995_4838_1_1057 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_360 (ec53995_4838_1_1045 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)

private theorem ec53995_4838_1_1059 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_1058 p)

private theorem ec53995_4838_1_1060 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_1058 p)

private theorem ec53995_4838_1_1062 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_1058 p)

private theorem ec53995_4838_1_1063 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_1058 p)

private theorem ec53995_4838_1_1064 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_1058 p)

private theorem ec53995_4838_1_1065 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_1058 p)

private theorem ec53995_4838_1_1066 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4838_1_1058 p)

private theorem ec53995_4838_1_1067 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4838_1_1058 p)

private theorem ec53995_4838_1_1068 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630 ec53995_4838_1_17 ec53995_4838_1_234 :=
  ec53995_4838_1_723 ec53995_4838_1_17 ec53995_4838_1_34 ec53995_4838_1_234 ec53995_4838_1_1020

private theorem ec53995_4838_1_1070 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) ec53995_4838_1_879 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec53995_4838_1_879) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1025 p ec53995_4838_1_879 Bool.false (nat_lit 6399)

private theorem ec53995_4838_1_1073 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) ec53995_4838_1_73 ec53995_4838_1_411 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1058 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4838_1_73) (Nat.mul n ec53995_4838_1_411) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1064 p ec53995_4838_1_73 ec53995_4838_1_411

private theorem ec53995_4838_1_1077 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4838_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_175 (nat_lit 1)) :=
  ec53995_4838_1_720 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_4838_1_1068

private theorem ec53995_4838_1_1082 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)

private theorem ec53995_4838_1_1084 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)

private theorem ec53995_4838_1_1085 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_448 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)

private theorem ec53995_4838_1_1086 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 181309136790747561940746240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 181309136790747561940746240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 181309136790747561940746240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_448 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)

private theorem ec53995_4838_1_1087 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4838_1_1083 p η)

private theorem ec53995_4838_1_1088 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_1083 p η)

private theorem ec53995_4838_1_1089 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_1083 p η)

private theorem ec53995_4838_1_1090 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p) ec53995_4838_1_62 ec53995_4838_1_407 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_880 p ec53995_4838_1_62 ec53995_4838_1_363 ec53995_4838_1_407 (ec53995_4838_1_1043 p)

private theorem ec53995_4838_1_1091 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4838_1_1083 p η)

private theorem ec53995_4838_1_1092 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_1083 p η)

private theorem ec53995_4838_1_1093 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4838_1_1083 p η)

private theorem ec53995_4838_1_1094 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_1083 p η)

private theorem ec53995_4838_1_1095 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_1083 p η)

private theorem ec53995_4838_1_1096 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_1083 p η)

private theorem ec53995_4838_1_1102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) ec53995_4838_1_73 ec53995_4838_1_470 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4838_1_73) (Nat.mul n ec53995_4838_1_470) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1089 p η ec53995_4838_1_73 ec53995_4838_1_470

private theorem ec53995_4838_1_1104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)

private theorem ec53995_4838_1_1105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_346 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)

private theorem ec53995_4838_1_1106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)

private theorem ec53995_4838_1_1107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_335 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)

private theorem ec53995_4838_1_1108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_346 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)

private theorem ec53995_4838_1_1110 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_335 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)

private theorem ec53995_4838_1_1112 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)

private theorem ec53995_4838_1_1113 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)

private theorem ec53995_4838_1_1114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_1109 p η)

private theorem ec53995_4838_1_1115 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4838_1_1111 p η)

private theorem ec53995_4838_1_1116 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4838_1_1111 p η)

private theorem ec53995_4838_1_1117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_1111 p η)

private theorem ec53995_4838_1_1118 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_1111 p η)

private theorem ec53995_4838_1_1119 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_1111 p η)

private theorem ec53995_4838_1_1120 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_1111 p η)

private theorem ec53995_4838_1_1121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_1109 p η)

private theorem ec53995_4838_1_1122 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_1109 p η)

private theorem ec53995_4838_1_1123 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4838_1_1109 p η)

private theorem ec53995_4838_1_1124 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4838_1_1109 p η)

private theorem ec53995_4838_1_1132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p) ec53995_4838_1_0 ec53995_4838_1_236 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_880 p ec53995_4838_1_0 ec53995_4838_1_139 ec53995_4838_1_236 (ec53995_4838_1_1090 p)

private theorem ec53995_4838_1_1134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p)) ec53995_4838_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_155 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_883 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3856920)) (ec53995_4838_1_1132 p)

private theorem ec53995_4838_1_1136 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_347 (ec53995_4838_1_983 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1015 p ec53995_4838_1_347 (ec53995_4838_1_94 p) (ec53995_4838_1_983 p) (ec53995_4838_1_1019 p)

private theorem ec53995_4838_1_1142 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_132 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_4838_1_38 ec53995_4838_1_410 (Nat.add ec53995_4838_1_239 ec53995_4838_1_339) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_132 (nat_lit 0) (ec53995_4838_1_72 ec53995_4838_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4838_1_498) (ec53995_4838_1_496 ec53995_4838_1_1 ec53995_4838_1_132 ec53995_4838_1_194 ec53995_4838_1_507) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4838_1_498 ec53995_4838_1_239 ec53995_4838_1_339 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4838_1_498 ec53995_4838_1_169 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4838_1_498 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_73 (nat_lit 0) ec53995_4838_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4838_1_498) (ec53995_4838_1_512 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4838_1_861) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4838_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_4838_1_73) ec53995_4838_1_132 ec53995_4838_1_156 ec53995_4838_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4838_1_498 ec53995_4838_1_73 ec53995_4838_1_98 (nat_lit 1000000) (ec53995_4838_1_496 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4838_1_861)) (ec53995_4838_1_512 ec53995_4838_1_1 ec53995_4838_1_132 ec53995_4838_1_194 ec53995_4838_1_507) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_4838_1_132 ec53995_4838_1_73 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_4838_1_69)))

private theorem ec53995_4838_1_1143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_54 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_132 (ec53995_4838_1_54 p) ec53995_4838_1_1142 (ec53995_4838_1_202 p)

private theorem ec53995_4838_1_1144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4838_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_54 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_4838_1_132 (ec53995_4838_1_54 p) (ec53995_4838_1_202 p) ec53995_4838_1_1142

private theorem ec53995_4838_1_1145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_345 (ec53995_4838_1_1009 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1055 p ec53995_4838_1_345 (ec53995_4838_1_565 p) (ec53995_4838_1_1009 p) (ec53995_4838_1_1057 p)

private theorem ec53995_4838_1_1146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_39 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_54 p) (ec53995_4838_1_39 p) (ec53995_4838_1_1143 p) (ec53995_4838_1_147 p)

private theorem ec53995_4838_1_1147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_54 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_39 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4838_1_54 p) (ec53995_4838_1_39 p) (ec53995_4838_1_147 p) (ec53995_4838_1_1143 p)

private theorem ec53995_4838_1_1148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4838_1_23 p).2 (ec53995_4838_1_1146 p)

private theorem ec53995_4838_1_1150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_39 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false η)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec53995_4838_1_39 p) η).2 (ec53995_4838_1_1148 p)

private theorem ec53995_4838_1_1151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4838_1_39 p) ec53995_4838_1_51) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4838_1_312 p).1 (ec53995_4838_1_1146 p)

private theorem ec53995_4838_1_1153 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4838_1_373 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4838_1_39 p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53995_4838_1_373 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) (ec53995_4838_1_39 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_68 (ec53995_4838_1_373 p) (ec53995_4838_1_39 p) (ec53995_4838_1_1151 p)

private theorem ec53995_4838_1_1155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)

private theorem ec53995_4838_1_1156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)

private theorem ec53995_4838_1_1157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)

private theorem ec53995_4838_1_1159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785090135949540234364880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785090135949540234364880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785090135949540234364880) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)

private theorem ec53995_4838_1_1160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4838_1_1158 p η)

private theorem ec53995_4838_1_1161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_1158 p η)

private theorem ec53995_4838_1_1162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_1158 p η)

private theorem ec53995_4838_1_1163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4838_1_1158 p η)

private theorem ec53995_4838_1_1164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_1158 p η)

private theorem ec53995_4838_1_1165 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_1158 p η)

private theorem ec53995_4838_1_1166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4838_1_1158 p η)

private theorem ec53995_4838_1_1167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_1158 p η)

private theorem ec53995_4838_1_1168 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_1158 p η)

private theorem ec53995_4838_1_1169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)) (Nat.add ec53995_4838_1_1051 ec53995_4838_1_1128) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 63573772) ec53995_4838_1_359 (Nat.add ec53995_4838_1_1051 ec53995_4838_1_1128)) Bool.true → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) (Nat.add ec53995_4838_1_1051 ec53995_4838_1_1128)

private theorem ec53995_4838_1_1170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) ec53995_4838_1_73 ec53995_4838_1_640 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4838_1_73) (Nat.mul n ec53995_4838_1_640) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1165 p η ec53995_4838_1_73 ec53995_4838_1_640

private theorem ec53995_4838_1_1171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_58 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_371 p) (ec53995_4838_1_58 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_370 p) (ec53995_4838_1_371 p) ((ec53995_4838_1_114 p ec53995_4838_1_45 ((by decide +kernel))).2.1 (ec53995_4838_1_1146 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4838_1_371 p) (ec53995_4838_1_370 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4838_1_45))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53995_4838_1_340 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec53995_4838_1_11 p).2.1)

private theorem ec53995_4838_1_1172 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_58 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_66 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4838_1_58 p) (ec53995_4838_1_66 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.bounds p).2.1 (ec53995_4838_1_1171 p)

private theorem ec53995_4838_1_1173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_281 p η) (ec53995_4838_1_58 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_281 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4838_1_58 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec53995_4838_1_281 p η) (ec53995_4838_1_58 p)).1 ((ec53995_4838_1_8 p).2 (ec53995_4838_1_1171 p))

private theorem ec53995_4838_1_1174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_326 (ec53995_4838_1_964 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1015 p ec53995_4838_1_326 ec53995_4838_1_188 (ec53995_4838_1_964 p) (ec53995_4838_1_1136 p)

private theorem ec53995_4838_1_1175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_412 (ec53995_4838_1_1076 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_412 (ec53995_4838_1_4 η) (ec53995_4838_1_1076 p η) (ec53995_4838_1_1084 p η)

private theorem ec53995_4838_1_1176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_646 p η) (ec53995_4838_1_680 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist η (ec53995_4838_1_588 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_438 p) (ec53995_4838_1_86 p)) (ec53995_4838_1_646 p η) (ec53995_4838_1_680 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_4838_1_118 η (ec53995_4838_1_588 p)) (ec53995_4838_1_646 p η) (ec53995_4838_1_756 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge η (ec53995_4838_1_588 p) (ec53995_4838_1_286 η) (ec53995_4838_1_698 p) (ec53995_4838_1_756 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (ec53995_4838_1_595 p) (ec53995_4838_1_129 η (ec53995_4838_1_698 p) (ec53995_4838_1_698 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53995_4838_1_698 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4838_1_588 p) η (ec53995_4838_1_698 p) (ec53995_4838_1_286 η) (ec53995_4838_1_756 p η) (ec53995_4838_1_595 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR η (ec53995_4838_1_698 p) ec53995_4838_1_73 (ec53995_4838_1_698 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53995_4838_1_698 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add η (ec53995_4838_1_438 p) (ec53995_4838_1_86 p) (ec53995_4838_1_539 p η) (ec53995_4838_1_285 p η) (ec53995_4838_1_561 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg η (ec53995_4838_1_58 p) (ec53995_4838_1_270 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4838_1_270 p η)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec53995_4838_1_438 p) (ec53995_4838_1_58 p))

private theorem ec53995_4838_1_1178 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_570 p η) (ec53995_4838_1_599 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_282 p η (ec53995_4838_1_322 p) (ec53995_4838_1_350 p) (ec53995_4838_1_570 p η) (ec53995_4838_1_599 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_4838_1_357 p η (ec53995_4838_1_322 p)) (ec53995_4838_1_570 p η) (ec53995_4838_1_686 p η) (ec53995_4838_1_283 p η (ec53995_4838_1_322 p) (ec53995_4838_1_436 p η) (ec53995_4838_1_488 p) (ec53995_4838_1_686 p η) (ec53995_4838_1_932 p η) (ec53995_4838_1_334 p) (ec53995_4838_1_358 p η (ec53995_4838_1_488 p) (ec53995_4838_1_586 p η) (ec53995_4838_1_898 p η))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge η (ec53995_4838_1_480 p) (ec53995_4838_1_286 η) (ec53995_4838_1_619 p) (ec53995_4838_1_686 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53995_4838_1_322 p) (ec53995_4838_1_39 p) (ec53995_4838_1_488 p) (ec53995_4838_1_330 p) (ec53995_4838_1_619 p) (ec53995_4838_1_334 p) (ec53995_4838_1_75 p) (ec53995_4838_1_82 p (ec53995_4838_1_488 p) ec53995_4838_1_73 (ec53995_4838_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53995_4838_1_488 p)))) (ec53995_4838_1_82 p (ec53995_4838_1_286 η) (ec53995_4838_1_488 p) (ec53995_4838_1_586 p η) (ec53995_4838_1_898 p η)))) (ec53995_4838_1_611 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53995_4838_1_44 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))

private theorem ec53995_4838_1_1179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_321 (ec53995_4838_1_1072 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1112 p η ec53995_4838_1_321 (ec53995_4838_1_867 p η) (ec53995_4838_1_1072 p η) (ec53995_4838_1_1113 p η)

private theorem ec53995_4838_1_1180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) ec53995_4838_1_324 (ec53995_4838_1_1071 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1104 p η ec53995_4838_1_324 (ec53995_4838_1_867 p η) (ec53995_4838_1_1071 p η) (ec53995_4838_1_1106 p η)

private theorem ec53995_4838_1_1181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)) (ec53995_4838_1_39 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_360 ec53995_4838_1_320) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1056 p ec53995_4838_1_320 (ec53995_4838_1_39 p) (ec53995_4838_1_997 p) (ec53995_4838_1_1145 p)

private theorem ec53995_4838_1_1182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_320 (ec53995_4838_1_997 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1055 p ec53995_4838_1_320 (ec53995_4838_1_39 p) (ec53995_4838_1_997 p) (ec53995_4838_1_1145 p)

private theorem ec53995_4838_1_1184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_295 (ec53995_4838_1_942 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1015 p ec53995_4838_1_295 ec53995_4838_1_33 (ec53995_4838_1_942 p) (ec53995_4838_1_1174 p)

private theorem ec53995_4838_1_1185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_247 (ec53995_4838_1_882 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1015 p ec53995_4838_1_247 (ec53995_4838_1_408 p) (ec53995_4838_1_882 p) (ec53995_4838_1_1184 p)

private theorem ec53995_4838_1_1186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_303 (ec53995_4838_1_969 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1055 p ec53995_4838_1_303 (ec53995_4838_1_373 p) (ec53995_4838_1_969 p) (ec53995_4838_1_1182 p)

private theorem ec53995_4838_1_1187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)) (ec53995_4838_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_360 ec53995_4838_1_303) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1056 p ec53995_4838_1_303 (ec53995_4838_1_373 p) (ec53995_4838_1_969 p) (ec53995_4838_1_1182 p)

private theorem ec53995_4838_1_1188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_380 (ec53995_4838_1_1069 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_380 (ec53995_4838_1_458 p η) (ec53995_4838_1_1069 p η) (ec53995_4838_1_1175 p η)

private theorem ec53995_4838_1_1189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)) (ec53995_4838_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_335 ec53995_4838_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1107 p η ec53995_4838_1_307 (ec53995_4838_1_398 p) (ec53995_4838_1_1050 p η) (ec53995_4838_1_1180 p η)

private theorem ec53995_4838_1_1190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) ec53995_4838_1_307 (ec53995_4838_1_1050 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1104 p η ec53995_4838_1_307 (ec53995_4838_1_398 p) (ec53995_4838_1_1050 p η) (ec53995_4838_1_1180 p η)

private theorem ec53995_4838_1_1191 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_308 (ec53995_4838_1_1049 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1112 p η ec53995_4838_1_308 (ec53995_4838_1_398 p) (ec53995_4838_1_1049 p η) (ec53995_4838_1_1179 p η)

private theorem ec53995_4838_1_1192 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_233 (ec53995_4838_1_848 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1015 p ec53995_4838_1_233 ec53995_4838_1_36 (ec53995_4838_1_848 p) (ec53995_4838_1_1185 p)

private theorem ec53995_4838_1_1193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_248 (ec53995_4838_1_924 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1055 p ec53995_4838_1_248 (ec53995_4838_1_431 p) (ec53995_4838_1_924 p) (ec53995_4838_1_1186 p)

private theorem ec53995_4838_1_1194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_183 (ec53995_4838_1_782 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1015 p ec53995_4838_1_183 ec53995_4838_1_35 (ec53995_4838_1_782 p) (ec53995_4838_1_1192 p)

private theorem ec53995_4838_1_1195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_361 (ec53995_4838_1_1039 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_361 (ec53995_4838_1_408 p) (ec53995_4838_1_1039 p η) (ec53995_4838_1_1188 p η)

private theorem ec53995_4838_1_1196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4838_1_363) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_359 ec53995_4838_1_95) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1018 p ec53995_4838_1_95 ec53995_4838_1_363 (ec53995_4838_1_538 p) (ec53995_4838_1_1194 p)

private theorem ec53995_4838_1_1197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_95 (ec53995_4838_1_538 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1015 p ec53995_4838_1_95 ec53995_4838_1_363 (ec53995_4838_1_538 p) (ec53995_4838_1_1194 p)

private theorem ec53995_4838_1_1198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)) ec53995_4838_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_359 ec53995_4838_1_95) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1016 p ec53995_4838_1_95 ec53995_4838_1_363 (ec53995_4838_1_538 p) (ec53995_4838_1_1194 p)

private theorem ec53995_4838_1_1199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_195 (ec53995_4838_1_903 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1055 p ec53995_4838_1_195 (ec53995_4838_1_112 p) (ec53995_4838_1_903 p) (ec53995_4838_1_1193 p)

private theorem ec53995_4838_1_1200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_246 (ec53995_4838_1_1033 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1112 p η ec53995_4838_1_246 (ec53995_4838_1_418 p η) (ec53995_4838_1_1033 p η) (ec53995_4838_1_1191 p η)

private theorem ec53995_4838_1_1201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) ec53995_4838_1_261 (ec53995_4838_1_1034 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1104 p η ec53995_4838_1_261 (ec53995_4838_1_418 p η) (ec53995_4838_1_1034 p η) (ec53995_4838_1_1190 p η)

private theorem ec53995_4838_1_1202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_598 (ec53995_4838_1_1149 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_598 (ec53995_4838_1_4 η) (ec53995_4838_1_1149 p η) (ec53995_4838_1_1155 p η)

private theorem ec53995_4838_1_1203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_43 ec53995_4838_1_349 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1015 p ec53995_4838_1_43 (ec53995_4838_1_112 p) ec53995_4838_1_349 (ec53995_4838_1_1197 p)

private theorem ec53995_4838_1_1204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p)) (ec53995_4838_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_359 ec53995_4838_1_43) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1016 p ec53995_4838_1_43 (ec53995_4838_1_112 p) ec53995_4838_1_349 (ec53995_4838_1_1197 p)

private theorem ec53995_4838_1_1205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_176 (ec53995_4838_1_821 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1055 p ec53995_4838_1_176 ec53995_4838_1_363 (ec53995_4838_1_821 p) (ec53995_4838_1_1199 p)

private theorem ec53995_4838_1_1206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63573772) ec53995_4838_1_359 (ec53995_4838_1_1002 p) ec53995_4838_1_24 ec53995_4838_1_222 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1015 p ec53995_4838_1_24 ec53995_4838_1_34 ec53995_4838_1_222 (ec53995_4838_1_1203 p)

private theorem ec53995_4838_1_1207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_341 (ec53995_4838_1_1008 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_341 (ec53995_4838_1_298 p η) (ec53995_4838_1_1008 p) (ec53995_4838_1_1195 p η)

private theorem ec53995_4838_1_1208 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_97 (ec53995_4838_1_714 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1055 p ec53995_4838_1_97 (ec53995_4838_1_117 p) (ec53995_4838_1_714 p) (ec53995_4838_1_1205 p)

private theorem ec53995_4838_1_1209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) ec53995_4838_1_199 (ec53995_4838_1_995 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1104 p η ec53995_4838_1_199 (ec53995_4838_1_599 p η) (ec53995_4838_1_995 p η) (ec53995_4838_1_1201 p η)

private theorem ec53995_4838_1_1210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_191 (ec53995_4838_1_994 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1112 p η ec53995_4838_1_191 (ec53995_4838_1_599 p η) (ec53995_4838_1_994 p η) (ec53995_4838_1_1200 p η)

private theorem ec53995_4838_1_1211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) ec53995_4838_1_975 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_862 ec53995_4838_1_975) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_862 ec53995_4838_1_975 Bool.false Bool.false (ec53995_4838_1_1025 p ec53995_4838_1_856 Bool.false (nat_lit 313599) (ec53995_4838_1_1024 p ec53995_4838_1_188 (ec53995_4838_1_94 p) ec53995_4838_1_597 ec53995_4838_1_607 (ec53995_4838_1_1018 p ec53995_4838_1_326 ec53995_4838_1_188 (ec53995_4838_1_964 p) (ec53995_4838_1_1136 p)) (ec53995_4838_1_1016 p ec53995_4838_1_347 (ec53995_4838_1_94 p) (ec53995_4838_1_983 p) (ec53995_4838_1_1019 p)) (ec53995_4838_1_1144 p)))

private theorem ec53995_4838_1_1212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_63 (ec53995_4838_1_377 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1055 p ec53995_4838_1_63 (ec53995_4838_1_409 p) (ec53995_4838_1_377 p) (ec53995_4838_1_1208 p)

private theorem ec53995_4838_1_1213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_316 (ec53995_4838_1_982 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_316 (ec53995_4838_1_373 p) (ec53995_4838_1_982 p) (ec53995_4838_1_1207 p η)

private theorem ec53995_4838_1_1214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)) (ec53995_4838_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_448 ec53995_4838_1_316) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1085 p η ec53995_4838_1_316 (ec53995_4838_1_373 p) (ec53995_4838_1_982 p) (ec53995_4838_1_1207 p η)

private theorem ec53995_4838_1_1215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) ec53995_4838_1_157 (ec53995_4838_1_962 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1104 p η ec53995_4838_1_157 (ec53995_4838_1_570 p η) (ec53995_4838_1_962 p η) (ec53995_4838_1_1209 p η)

private theorem ec53995_4838_1_1216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_154 (ec53995_4838_1_963 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1112 p η ec53995_4838_1_154 (ec53995_4838_1_570 p η) (ec53995_4838_1_963 p η) (ec53995_4838_1_1210 p η)

private theorem ec53995_4838_1_1217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) ec53995_4838_1_9 (ec53995_4838_1_242 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1055 p ec53995_4838_1_9 ec53995_4838_1_73 (ec53995_4838_1_242 p) (ec53995_4838_1_1212 p)

private theorem ec53995_4838_1_1218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p)) ec53995_4838_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_360 ec53995_4838_1_9) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1056 p ec53995_4838_1_9 ec53995_4838_1_73 (ec53995_4838_1_242 p) (ec53995_4838_1_1212 p)

private theorem ec53995_4838_1_1219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_300 (ec53995_4838_1_954 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_300 (ec53995_4838_1_431 p) (ec53995_4838_1_954 p) (ec53995_4838_1_1213 p η)

private theorem ec53995_4838_1_1220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_581 (ec53995_4838_1_1141 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_581 (ec53995_4838_1_408 p) (ec53995_4838_1_1141 p η) (ec53995_4838_1_1202 p η)

private theorem ec53995_4838_1_1221 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_101 (ec53995_4838_1_938 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1112 p η ec53995_4838_1_101 (ec53995_4838_1_270 p η) (ec53995_4838_1_938 p η) (ec53995_4838_1_1216 p η)

private theorem ec53995_4838_1_1222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) ec53995_4838_1_109 (ec53995_4838_1_936 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1104 p η ec53995_4838_1_109 (ec53995_4838_1_270 p η) (ec53995_4838_1_936 p η) (ec53995_4838_1_1215 p η)

private theorem ec53995_4838_1_1223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)) (ec53995_4838_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_448 ec53995_4838_1_275) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1085 p η ec53995_4838_1_275 (ec53995_4838_1_112 p) (ec53995_4838_1_923 p) (ec53995_4838_1_1219 p η)

private theorem ec53995_4838_1_1224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_275 (ec53995_4838_1_923 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_275 (ec53995_4838_1_112 p) (ec53995_4838_1_923 p) (ec53995_4838_1_1219 p η)

private theorem ec53995_4838_1_1225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_48 (ec53995_4838_1_870 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1112 p η ec53995_4838_1_48 (ec53995_4838_1_539 p η) (ec53995_4838_1_870 p η) (ec53995_4838_1_1221 p η)

private theorem ec53995_4838_1_1226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) ec53995_4838_1_42 (ec53995_4838_1_871 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1104 p η ec53995_4838_1_42 (ec53995_4838_1_539 p η) (ec53995_4838_1_871 p η) (ec53995_4838_1_1222 p η)

private theorem ec53995_4838_1_1227 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) ec53995_4838_1_896 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_823 ec53995_4838_1_896) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_823 ec53995_4838_1_896 Bool.false Bool.false (ec53995_4838_1_1025 p ec53995_4838_1_809 Bool.false (nat_lit 313599) (ec53995_4838_1_1024 p (ec53995_4838_1_94 p) (ec53995_4838_1_112 p) ec53995_4838_1_612 ec53995_4838_1_444 (ec53995_4838_1_1018 p ec53995_4838_1_347 (ec53995_4838_1_94 p) (ec53995_4838_1_983 p) (ec53995_4838_1_1019 p)) (ec53995_4838_1_1204 p) (ec53995_4838_1_1147 p)))

private theorem ec53995_4838_1_1228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_201 (ec53995_4838_1_860 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_201 (ec53995_4838_1_406 p) (ec53995_4838_1_860 p) (ec53995_4838_1_1224 p η)

private theorem ec53995_4838_1_1229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) ec53995_4838_1_30 (ec53995_4838_1_688 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1104 p η ec53995_4838_1_30 (ec53995_4838_1_537 p) (ec53995_4838_1_688 p η) (ec53995_4838_1_1226 p η)

private theorem ec53995_4838_1_1230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_26 (ec53995_4838_1_691 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1112 p η ec53995_4838_1_26 (ec53995_4838_1_537 p) (ec53995_4838_1_691 p η) (ec53995_4838_1_1225 p η)

private theorem ec53995_4838_1_1231 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) (ec53995_4838_1_537 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_346 ec53995_4838_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1108 p η ec53995_4838_1_26 (ec53995_4838_1_537 p) (ec53995_4838_1_691 p η) (ec53995_4838_1_1225 p η)

private theorem ec53995_4838_1_1232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_149 (ec53995_4838_1_792 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_149 (ec53995_4838_1_117 p) (ec53995_4838_1_792 p) (ec53995_4838_1_1228 p η)

private theorem ec53995_4838_1_1233 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_551 (ec53995_4838_1_1138 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_551 (ec53995_4838_1_458 p η) (ec53995_4838_1_1138 p η) (ec53995_4838_1_1220 p η)

private theorem ec53995_4838_1_1234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_116 (ec53995_4838_1_692 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_116 (ec53995_4838_1_39 p) (ec53995_4838_1_692 p) (ec53995_4838_1_1232 p η)

private theorem ec53995_4838_1_1235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_53 (ec53995_4838_1_379 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_53 ec53995_4838_1_363 (ec53995_4838_1_379 p) (ec53995_4838_1_1234 p η)

private theorem ec53995_4838_1_1236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) ec53995_4838_1_2 ec53995_4838_1_214 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1082 p η ec53995_4838_1_2 (ec53995_4838_1_111 p) ec53995_4838_1_214 (ec53995_4838_1_1235 p η)

private theorem ec53995_4838_1_1237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)) ec53995_4838_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_448 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1085 p η (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 181309136790747561940746240)) (ec53995_4838_1_1236 p η)

private theorem ec53995_4838_1_1238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_536 (ec53995_4838_1_1137 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_536 (ec53995_4838_1_298 p η) (ec53995_4838_1_1137 p η) (ec53995_4838_1_1233 p η)

private theorem ec53995_4838_1_1239 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec53995_4838_1_408 p) (ec53995_4838_1_122 p ec53995_4838_1_391) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_560 ec53995_4838_1_754) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1024 p (ec53995_4838_1_408 p) (ec53995_4838_1_122 p ec53995_4838_1_391) ec53995_4838_1_560 ec53995_4838_1_754 (ec53995_4838_1_1018 p ec53995_4838_1_247 (ec53995_4838_1_408 p) (ec53995_4838_1_882 p) (ec53995_4838_1_1184 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4838_1_1017 p) (ec53995_4838_1_112 p) ec53995_4838_1_391 ec53995_4838_1_444 ec53995_4838_1_516 (ec53995_4838_1_1204 p) (ec53995_4838_1_1047 p (nat_lit 2) (ec53995_4838_1_1198 p)))

private theorem ec53995_4838_1_1240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.mul (Nat.succ (nat_lit 819199)) ec53995_4838_1_709) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1062 p ec53995_4838_1_709 Bool.false (nat_lit 819199) (ec53995_4838_1_1060 p (ec53995_4838_1_111 p) (ec53995_4838_1_117 p) ec53995_4838_1_383 ec53995_4838_1_484 (ec53995_4838_1_1054 p (nat_lit 1) (ec53995_4838_1_111 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45288601375364320854026000)) (ec53995_4838_1_1217 p)) (ec53995_4838_1_1056 p ec53995_4838_1_97 (ec53995_4838_1_117 p) (ec53995_4838_1_714 p) (ec53995_4838_1_1205 p)) (ec53995_4838_1_1172 p))

private theorem ec53995_4838_1_1241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_4838_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_39 p) ec53995_4838_1_119) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_554 ec53995_4838_1_804) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1059 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_4838_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_39 p) ec53995_4838_1_119) ec53995_4838_1_554 ec53995_4838_1_804 (ec53995_4838_1_1063 p (ec53995_4838_1_112 p) ec53995_4838_1_528 (nat_lit 65536) (ec53995_4838_1_1054 p ec53995_4838_1_195 (ec53995_4838_1_112 p) (ec53995_4838_1_903 p) (ec53995_4838_1_1193 p))) (ec53995_4838_1_1066 p (ec53995_4838_1_39 p) ec53995_4838_1_119 ec53995_4838_1_596 ec53995_4838_1_452 (ec53995_4838_1_1181 p) (ec53995_4838_1_1073 p (nat_lit 1048576) (ec53995_4838_1_1218 p)))

private theorem ec53995_4838_1_1242 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_554 ec53995_4838_1_804) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1241 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53995_4838_1_39 p)).2.1 (ec53995_4838_1_32 p))

private theorem ec53995_4838_1_1243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_722 (Nat.add ec53995_4838_1_566 ec53995_4838_1_866) (Bool.or Bool.true Bool.true) :=
  ec53995_4838_1_727 ec53995_4838_1_566 ec53995_4838_1_866 Bool.true Bool.true (ec53995_4838_1_728 ec53995_4838_1_532 Bool.true (nat_lit 38399) (ec53995_4838_1_731 ec53995_4838_1_136 ec53995_4838_1_74 ec53995_4838_1_260 ec53995_4838_1_344 (ec53995_4838_1_831 (nat_lit 69) ec53995_4838_1_1077) (ec53995_4838_1_730 ec53995_4838_1_33 ec53995_4838_1_327 (nat_lit 100) (ec53995_4838_1_725 ec53995_4838_1_100 ec53995_4838_1_33 ec53995_4838_1_493 ec53995_4838_1_721)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53995_4838_1_106 ec53995_4838_1_665 (Nat.add ec53995_4838_1_413 ec53995_4838_1_464) ec53995_4838_1_136 ec53995_4838_1_74 (Nat.mul (nat_lit 69) ec53995_4838_1_165) (Nat.mul (nat_lit 100) ec53995_4838_1_264) (ec53995_4838_1_748 ec53995_4838_1_73 ec53995_4838_1_165 (nat_lit 69) (ec53995_4838_1_744 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_4838_1_1032)) (ec53995_4838_1_750 ec53995_4838_1_33 ec53995_4838_1_264 (nat_lit 100) (ec53995_4838_1_742 ec53995_4838_1_55 ec53995_4838_1_33 ec53995_4838_1_577 ec53995_4838_1_737)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4838_1_733 ec53995_4838_1_413 ec53995_4838_1_464 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4838_1_733 ec53995_4838_1_136 ec53995_4838_1_384 ec53995_4838_1_218 ec53995_4838_1_256 (ec53995_4838_1_750 ec53995_4838_1_73 ec53995_4838_1_160 (nat_lit 69) (ec53995_4838_1_742 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53995_4838_1_1032)) (ec53995_4838_1_748 ec53995_4838_1_363 ec53995_4838_1_192 (nat_lit 100) (ec53995_4838_1_744 ec53995_4838_1_27 ec53995_4838_1_363 ec53995_4838_1_204 ec53995_4838_1_967)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4838_1_733 ec53995_4838_1_420 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4838_1_733 ec53995_4838_1_363 ec53995_4838_1_33 ec53995_4838_1_193 ec53995_4838_1_262 (ec53995_4838_1_742 ec53995_4838_1_27 ec53995_4838_1_363 ec53995_4838_1_204 ec53995_4838_1_967) (ec53995_4838_1_744 ec53995_4838_1_55 ec53995_4838_1_33 ec53995_4838_1_577 ec53995_4838_1_737) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53995_4838_1_727 ec53995_4838_1_540 ec53995_4838_1_701 Bool.true Bool.false (ec53995_4838_1_728 ec53995_4838_1_508 Bool.true (nat_lit 99) (ec53995_4838_1_731 ec53995_4838_1_135 ec53995_4838_1_79 ec53995_4838_1_279 ec53995_4838_1_317 (ec53995_4838_1_831 (nat_lit 61479) ec53995_4838_1_1077) (ec53995_4838_1_730 ec53995_4838_1_35 ec53995_4838_1_293 (nat_lit 6400) (ec53995_4838_1_725 ec53995_4838_1_40 ec53995_4838_1_35 ec53995_4838_1_355 ec53995_4838_1_961)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec53995_4838_1_91 ec53995_4838_1_492 (Nat.add ec53995_4838_1_489 ec53995_4838_1_490) ec53995_4838_1_135 ec53995_4838_1_79 (Nat.mul (nat_lit 61479) ec53995_4838_1_166) (Nat.mul (nat_lit 6400) ec53995_4838_1_206) (ec53995_4838_1_606 ec53995_4838_1_73 ec53995_4838_1_166 (nat_lit 61479) (ec53995_4838_1_600 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_4838_1_971)) (ec53995_4838_1_613 ec53995_4838_1_35 ec53995_4838_1_206 (nat_lit 6400) (ec53995_4838_1_604 ec53995_4838_1_21 ec53995_4838_1_35 ec53995_4838_1_210 ec53995_4838_1_909)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4838_1_601 ec53995_4838_1_489 ec53995_4838_1_490 Bool.true Bool.false (ec53995_4838_1_608 ec53995_4838_1_441 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4838_1_601 ec53995_4838_1_130 ec53995_4838_1_77 ec53995_4838_1_211 ec53995_4838_1_297 (ec53995_4838_1_613 ec53995_4838_1_73 ec53995_4838_1_152 (nat_lit 20493) (ec53995_4838_1_604 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53995_4838_1_971)) (ec53995_4838_1_606 ec53995_4838_1_36 ec53995_4838_1_269 (nat_lit 12800) (ec53995_4838_1_600 ec53995_4838_1_49 ec53995_4838_1_36 ec53995_4838_1_348 ec53995_4838_1_605)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53995_4838_1_113 ec53995_4838_1_670 (Nat.add ec53995_4838_1_466 ec53995_4838_1_520) ec53995_4838_1_130 ec53995_4838_1_77 (Nat.mul (nat_lit 20493) ec53995_4838_1_150) (Nat.mul (nat_lit 12800) ec53995_4838_1_257) (ec53995_4838_1_746 ec53995_4838_1_73 ec53995_4838_1_150 (nat_lit 20493) (ec53995_4838_1_734 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_4838_1_1031)) (ec53995_4838_1_751 ec53995_4838_1_36 ec53995_4838_1_257 (nat_lit 12800) (ec53995_4838_1_741 ec53995_4838_1_64 ec53995_4838_1_36 ec53995_4838_1_568 ec53995_4838_1_738)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4838_1_743 ec53995_4838_1_466 ec53995_4838_1_520 Bool.true Bool.false (ec53995_4838_1_747 ec53995_4838_1_424 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4838_1_743 ec53995_4838_1_136 ec53995_4838_1_384 ec53995_4838_1_229 ec53995_4838_1_253 (ec53995_4838_1_751 ec53995_4838_1_73 ec53995_4838_1_153 (nat_lit 69) (ec53995_4838_1_741 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53995_4838_1_1031)) (ec53995_4838_1_746 ec53995_4838_1_363 ec53995_4838_1_228 (nat_lit 100) (ec53995_4838_1_734 ec53995_4838_1_14 ec53995_4838_1_363 ec53995_4838_1_196 ec53995_4838_1_966)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53995_4838_1_747 ec53995_4838_1_471 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53995_4838_1_743 ec53995_4838_1_400 ec53995_4838_1_80 ec53995_4838_1_263 ec53995_4838_1_292 (ec53995_4838_1_751 ec53995_4838_1_363 ec53995_4838_1_208 (nat_lit 594) (ec53995_4838_1_741 ec53995_4838_1_14 ec53995_4838_1_363 ec53995_4838_1_196 ec53995_4838_1_966)) (ec53995_4838_1_746 ec53995_4838_1_36 ec53995_4838_1_272 (nat_lit 256) (ec53995_4838_1_734 ec53995_4838_1_64 ec53995_4838_1_36 ec53995_4838_1_568 ec53995_4838_1_738)) ec53995_4838_1_245)))))) (ec53995_4838_1_608 ec53995_4838_1_450 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4838_1_601 ec53995_4838_1_65 ec53995_4838_1_35 ec53995_4838_1_301 ec53995_4838_1_215 (ec53995_4838_1_613 ec53995_4838_1_36 ec53995_4838_1_268 (nat_lit 6) (ec53995_4838_1_604 ec53995_4838_1_49 ec53995_4838_1_36 ec53995_4838_1_348 ec53995_4838_1_605)) (ec53995_4838_1_600 ec53995_4838_1_21 ec53995_4838_1_35 ec53995_4838_1_210 ec53995_4838_1_909) ec53995_4838_1_137)))))) (ec53995_4838_1_728 ec53995_4838_1_673 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4838_1_722 ec53995_4838_1_232 ec53995_4838_1_34 ec53995_4838_1_543 ec53995_4838_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53995_4838_1_722 ec53995_4838_1_70 ec53995_4838_1_35 ec53995_4838_1_343 ec53995_4838_1_294 (ec53995_4838_1_732 ec53995_4838_1_33 ec53995_4838_1_323 (nat_lit 6) (ec53995_4838_1_720 ec53995_4838_1_100 ec53995_4838_1_33 ec53995_4838_1_493 ec53995_4838_1_721)) (ec53995_4838_1_720 ec53995_4838_1_40 ec53995_4838_1_35 ec53995_4838_1_355 ec53995_4838_1_961)) (ec53995_4838_1_725 ec53995_4838_1_17 ec53995_4838_1_34 ec53995_4838_1_234 ec53995_4838_1_1020) ec53995_4838_1_243)))

private theorem ec53995_4838_1_1244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_501 (ec53995_4838_1_1135 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_501 (ec53995_4838_1_537 p) (ec53995_4838_1_1135 p η) (ec53995_4838_1_1238 p η)

private theorem ec53995_4838_1_1245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_537 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_501) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_501 (ec53995_4838_1_537 p) (ec53995_4838_1_1135 p η) (ec53995_4838_1_1238 p η)

private theorem ec53995_4838_1_1246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_537 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_501) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_501 (ec53995_4838_1_537 p) (ec53995_4838_1_1135 p η) (ec53995_4838_1_1238 p η)

private theorem ec53995_4838_1_1247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_998 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_881 ec53995_4838_1_998) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_881 ec53995_4838_1_998 Bool.false Bool.true (ec53995_4838_1_1088 p η ec53995_4838_1_873 Bool.false (nat_lit 26411007) (ec53995_4838_1_1087 p η (ec53995_4838_1_182 p) (ec53995_4838_1_408 p) ec53995_4838_1_622 ec53995_4838_1_671 (ec53995_4838_1_1094 p η (ec53995_4838_1_112 p) ec53995_4838_1_617 (nat_lit 50) (ec53995_4838_1_1086 p η ec53995_4838_1_275 (ec53995_4838_1_112 p) (ec53995_4838_1_923 p) (ec53995_4838_1_1219 p η))) (ec53995_4838_1_1085 p η ec53995_4838_1_361 (ec53995_4838_1_408 p) (ec53995_4838_1_1039 p η) (ec53995_4838_1_1188 p η)) (ec53995_4838_1_314 p)))

private theorem ec53995_4838_1_1248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_458 p η) ec53995_4838_1_391) (Nat.add ec53995_4838_1_694 ec53995_4838_1_548) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1091 p η (ec53995_4838_1_458 p η) ec53995_4838_1_391 ec53995_4838_1_694 ec53995_4838_1_548 (ec53995_4838_1_1085 p η ec53995_4838_1_380 (ec53995_4838_1_458 p η) (ec53995_4838_1_1069 p η) (ec53995_4838_1_1175 p η)) (ec53995_4838_1_1089 p η ec53995_4838_1_363 ec53995_4838_1_535 (nat_lit 2) (ec53995_4838_1_1085 p η ec53995_4838_1_53 ec53995_4838_1_363 (ec53995_4838_1_379 p) (ec53995_4838_1_1234 p η)))

private theorem ec53995_4838_1_1249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec53995_4838_1_565 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_111 p) (ec53995_4838_1_409 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_614 ec53995_4838_1_696) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1067 p (ec53995_4838_1_565 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_111 p) (ec53995_4838_1_409 p)) ec53995_4838_1_614 ec53995_4838_1_696 (ec53995_4838_1_1054 p ec53995_4838_1_345 (ec53995_4838_1_565 p) (ec53995_4838_1_1009 p) (ec53995_4838_1_1057 p)) (ec53995_4838_1_1066 p (ec53995_4838_1_111 p) (ec53995_4838_1_409 p) ec53995_4838_1_396 ec53995_4838_1_460 (ec53995_4838_1_1056 p (nat_lit 1) (ec53995_4838_1_111 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45288601375364320854026000)) (ec53995_4838_1_1217 p)) (ec53995_4838_1_1056 p ec53995_4838_1_63 (ec53995_4838_1_409 p) (ec53995_4838_1_377 p) (ec53995_4838_1_1208 p)))

private theorem ec53995_4838_1_1250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53995_4838_1_874) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) (hη' : @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402))))) ↦ ec53995_4838_1_1088 p η ec53995_4838_1_874 Bool.false (nat_lit 3276799) (ec53995_4838_1_1095 p η (ec53995_4838_1_4 η) (ec53995_4838_1_406 p) ec53995_4838_1_703 ec53995_4838_1_594 (ec53995_4838_1_1086 p η ec53995_4838_1_412 (ec53995_4838_1_4 η) (ec53995_4838_1_1076 p η) (ec53995_4838_1_1084 p η)) (ec53995_4838_1_1085 p η ec53995_4838_1_201 (ec53995_4838_1_406 p) (ec53995_4838_1_860 p) (ec53995_4838_1_1224 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false η (ec53995_4838_1_374 p) hη' hη (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1612) ec53995_4838_1_56 (ec53995_4838_1_610 p) (Nat.add ec53995_4838_1_284 ec53995_4838_1_342) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_406 p) (nat_lit 0) (ec53995_4838_1_83 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4838_1_669 p)) (ec53995_4838_1_668 p (nat_lit 1) (ec53995_4838_1_406 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1612)) (ec53995_4838_1_944 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_669 p) ec53995_4838_1_284 ec53995_4838_1_342 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_669 p) ec53995_4838_1_197 Bool.false (nat_lit 401) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_669 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_112 p) (nat_lit 0) ec53995_4838_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4838_1_669 p)) (ec53995_4838_1_666 p ec53995_4838_1_18 (ec53995_4838_1_112 p) (ec53995_4838_1_478 p) (ec53995_4838_1_664 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_139 (ec53995_4838_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53995_4838_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_4838_1_73 (ec53995_4838_1_39 p) (ec53995_4838_1_1148 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4838_1_669 p) (ec53995_4838_1_162 p) (ec53995_4838_1_406 p) ec53995_4838_1_212 ec53995_4838_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4838_1_669 p) (ec53995_4838_1_112 p) ec53995_4838_1_170 (nat_lit 402) (ec53995_4838_1_668 p ec53995_4838_1_18 (ec53995_4838_1_112 p) (ec53995_4838_1_478 p) (ec53995_4838_1_664 p))) (ec53995_4838_1_666 p (nat_lit 1) (ec53995_4838_1_406 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1612)) (ec53995_4838_1_944 p)) (ec53995_4838_1_315 p))))))

private theorem ec53995_4838_1_1251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_539 p η) (ec53995_4838_1_570 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_429 ec53995_4838_1_475) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1124 p η (ec53995_4838_1_539 p η) (ec53995_4838_1_570 p η) ec53995_4838_1_429 ec53995_4838_1_475 (ec53995_4838_1_1105 p η ec53995_4838_1_48 (ec53995_4838_1_539 p η) (ec53995_4838_1_870 p η) (ec53995_4838_1_1221 p η)) (ec53995_4838_1_1108 p η ec53995_4838_1_154 (ec53995_4838_1_570 p η) (ec53995_4838_1_963 p η) (ec53995_4838_1_1210 p η))

private theorem ec53995_4838_1_1252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_539 p η) (ec53995_4838_1_570 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_417 ec53995_4838_1_474) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1115 p η (ec53995_4838_1_539 p η) (ec53995_4838_1_570 p η) ec53995_4838_1_417 ec53995_4838_1_474 (ec53995_4838_1_1110 p η ec53995_4838_1_42 (ec53995_4838_1_539 p η) (ec53995_4838_1_871 p η) (ec53995_4838_1_1222 p η)) (ec53995_4838_1_1107 p η ec53995_4838_1_157 (ec53995_4838_1_570 p η) (ec53995_4838_1_962 p η) (ec53995_4838_1_1209 p η))

private theorem ec53995_4838_1_1253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.mul (Nat.succ (nat_lit 1)) ec53995_4838_1_763) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1120 p η ec53995_4838_1_763 Bool.false (nat_lit 1) (ec53995_4838_1_1115 p η (ec53995_4838_1_570 p η) (ec53995_4838_1_599 p η) ec53995_4838_1_473 ec53995_4838_1_505 (ec53995_4838_1_1110 p η ec53995_4838_1_157 (ec53995_4838_1_570 p η) (ec53995_4838_1_962 p η) (ec53995_4838_1_1209 p η)) (ec53995_4838_1_1107 p η ec53995_4838_1_199 (ec53995_4838_1_599 p η) (ec53995_4838_1_995 p η) (ec53995_4838_1_1201 p η)) (ec53995_4838_1_1178 p η))

private theorem ec53995_4838_1_1254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.mul (Nat.succ (nat_lit 2499)) ec53995_4838_1_904) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1062 p ec53995_4838_1_904 Bool.true (nat_lit 2499) (ec53995_4838_1_1242 p)

private theorem ec53995_4838_1_1255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_429 ec53995_4838_1_475) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1251 p η (ec53995_4838_1_1004 p η)

private theorem ec53995_4838_1_1256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_417 ec53995_4838_1_474) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1252 p η (ec53995_4838_1_1004 p η)

private theorem ec53995_4838_1_1257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_815 ec53995_4838_1_468) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_815 ec53995_4838_1_468 Bool.false Bool.true (ec53995_4838_1_1025 p ec53995_4838_1_802 Bool.false (nat_lit 7349) (ec53995_4838_1_1024 p ec53995_4838_1_400 ec53995_4838_1_80 ec53995_4838_1_503 ec53995_4838_1_546 (ec53995_4838_1_1026 p ec53995_4838_1_363 ec53995_4838_1_485 (nat_lit 594) (ec53995_4838_1_1196 p)) (ec53995_4838_1_1022 p ec53995_4838_1_36 ec53995_4838_1_531 (nat_lit 256) (ec53995_4838_1_1016 p ec53995_4838_1_233 ec53995_4838_1_36 (ec53995_4838_1_848 p) (ec53995_4838_1_1185 p))) ec53995_4838_1_245)) (ec53995_4838_1_1025 p ec53995_4838_1_428 Bool.true (nat_lit 4301942) (ec53995_4838_1_1023 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_73 (nat_lit 0) ec53995_4838_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4838_1_1017 p)) (ec53995_4838_1_1016 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63573772)) (ec53995_4838_1_1206 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_4838_1_1258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) ec53995_4838_1_487 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_908 ec53995_4838_1_487) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1065 p ec53995_4838_1_908 ec53995_4838_1_487 Bool.true Bool.true (ec53995_4838_1_1254 p)

private theorem ec53995_4838_1_1259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_539 p η) (ec53995_4838_1_285 p η)) (Nat.add ec53995_4838_1_434 ec53995_4838_1_454) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1123 p η (ec53995_4838_1_539 p η) (ec53995_4838_1_285 p η) ec53995_4838_1_434 ec53995_4838_1_454 (ec53995_4838_1_1108 p η ec53995_4838_1_48 (ec53995_4838_1_539 p η) (ec53995_4838_1_870 p η) (ec53995_4838_1_1221 p η)) (ec53995_4838_1_1105 p η ec53995_4838_1_101 (ec53995_4838_1_270 p η) (ec53995_4838_1_938 p η) (ec53995_4838_1_1216 p η))

private theorem ec53995_4838_1_1260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_539 p η) (ec53995_4838_1_285 p η)) (Nat.add ec53995_4838_1_422 ec53995_4838_1_453) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1116 p η (ec53995_4838_1_539 p η) (ec53995_4838_1_285 p η) ec53995_4838_1_422 ec53995_4838_1_453 (ec53995_4838_1_1107 p η ec53995_4838_1_42 (ec53995_4838_1_539 p η) (ec53995_4838_1_871 p η) (ec53995_4838_1_1222 p η)) (ec53995_4838_1_1110 p η ec53995_4838_1_109 (ec53995_4838_1_270 p η) (ec53995_4838_1_936 p η) (ec53995_4838_1_1215 p η))

private theorem ec53995_4838_1_1261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_906 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_887 ec53995_4838_1_906) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) (hη' : @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402))))) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_887 ec53995_4838_1_906 Bool.false Bool.true (ec53995_4838_1_1250 p η hη hη')

private theorem ec53995_4838_1_1262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) ec53995_4838_1_816 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_785 ec53995_4838_1_816) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1118 p η ec53995_4838_1_785 ec53995_4838_1_816 Bool.false Bool.false (ec53995_4838_1_1253 p η)

private theorem ec53995_4838_1_1263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (ec53995_4838_1_298 p η) (ec53995_4838_1_209 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_652 ec53995_4838_1_878) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1095 p η (ec53995_4838_1_298 p η) (ec53995_4838_1_209 p η) ec53995_4838_1_652 ec53995_4838_1_878 (ec53995_4838_1_1086 p η ec53995_4838_1_341 (ec53995_4838_1_298 p η) (ec53995_4838_1_1008 p) (ec53995_4838_1_1195 p η)) (ec53995_4838_1_1091 p η (ec53995_4838_1_112 p) (ec53995_4838_1_4 η) ec53995_4838_1_616 ec53995_4838_1_704 (ec53995_4838_1_1223 p η) (ec53995_4838_1_1085 p η ec53995_4838_1_412 (ec53995_4838_1_4 η) (ec53995_4838_1_1076 p η) (ec53995_4838_1_1084 p η)))

private theorem ec53995_4838_1_1264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.mul (Nat.succ (nat_lit 1)) ec53995_4838_1_724) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1120 p η ec53995_4838_1_724 Bool.false (nat_lit 1) (ec53995_4838_1_1256 p η)

private theorem ec53995_4838_1_1265 :
    @LT.lt Real Real.instLT ec53995_4838_1_144 ec53995_4838_1_88 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec53995_4838_1_175 ec53995_4838_1_630 (Nat.add ec53995_4838_1_566 ec53995_4838_1_866) ec53995_4838_1_144 ec53995_4838_1_88 (Nat.mul (nat_lit 3519) ec53995_4838_1_198) (Nat.mul (nat_lit 256) ec53995_4838_1_274) (ec53995_4838_1_730 ec53995_4838_1_73 ec53995_4838_1_198 (nat_lit 3519) (ec53995_4838_1_725 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53995_4838_1_1068)) (ec53995_4838_1_732 ec53995_4838_1_34 ec53995_4838_1_274 (nat_lit 256) (ec53995_4838_1_720 ec53995_4838_1_17 ec53995_4838_1_34 ec53995_4838_1_234 ec53995_4838_1_1020)) (nat_lit 2499) ((by decide +kernel)) ec53995_4838_1_1243

private theorem ec53995_4838_1_1266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) ec53995_4838_1_762 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_718 ec53995_4838_1_762) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1114 p η ec53995_4838_1_718 ec53995_4838_1_762 Bool.false Bool.false (ec53995_4838_1_1255 p η)

private theorem ec53995_4838_1_1267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_806 ec53995_4838_1_813) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_806 ec53995_4838_1_813 Bool.false Bool.false (ec53995_4838_1_1025 p ec53995_4838_1_789 Bool.false (nat_lit 6399) (ec53995_4838_1_1027 p (ec53995_4838_1_182 p) (ec53995_4838_1_408 p) ec53995_4838_1_479 ec53995_4838_1_555 (ec53995_4838_1_1026 p (ec53995_4838_1_112 p) ec53995_4838_1_459 (nat_lit 50) (ec53995_4838_1_1018 p ec53995_4838_1_43 (ec53995_4838_1_112 p) ec53995_4838_1_349 (ec53995_4838_1_1197 p))) (ec53995_4838_1_1016 p ec53995_4838_1_247 (ec53995_4838_1_408 p) (ec53995_4838_1_882 p) (ec53995_4838_1_1184 p)) (ec53995_4838_1_314 p))) (ec53995_4838_1_1025 p ec53995_4838_1_799 Bool.false (nat_lit 1881599) (ec53995_4838_1_1027 p ec53995_4838_1_363 ec53995_4838_1_33 ec53995_4838_1_485 ec53995_4838_1_572 (ec53995_4838_1_1196 p) (ec53995_4838_1_1016 p ec53995_4838_1_295 ec53995_4838_1_33 (ec53995_4838_1_942 p) (ec53995_4838_1_1174 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))

private theorem ec53995_4838_1_1268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53995_4838_1_537 p))) (Nat.mul (nat_lit 2) ec53995_4838_1_830) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1161 p η (ec53995_4838_1_537 p) ec53995_4838_1_830 (nat_lit 2) (ec53995_4838_1_1245 p η)

private theorem ec53995_4838_1_1269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_824 ec53995_4838_1_840) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1065 p ec53995_4838_1_824 ec53995_4838_1_840 Bool.false Bool.false (ec53995_4838_1_1062 p ec53995_4838_1_811 Bool.false (nat_lit 819199) (ec53995_4838_1_1067 p (ec53995_4838_1_117 p) (ec53995_4838_1_39 p) ec53995_4838_1_482 ec53995_4838_1_596 (ec53995_4838_1_1054 p ec53995_4838_1_97 (ec53995_4838_1_117 p) (ec53995_4838_1_714 p) (ec53995_4838_1_1205 p)) (ec53995_4838_1_1181 p) (ec53995_4838_1_89 p))) (ec53995_4838_1_1062 p ec53995_4838_1_826 Bool.false (nat_lit 819199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4838_1_1058 p) (ec53995_4838_1_373 p) (ec53995_4838_1_431 p) ec53995_4838_1_583 ec53995_4838_1_550 (ec53995_4838_1_1054 p ec53995_4838_1_303 (ec53995_4838_1_373 p) (ec53995_4838_1_969 p) (ec53995_4838_1_1182 p)) (ec53995_4838_1_1056 p ec53995_4838_1_248 (ec53995_4838_1_431 p) (ec53995_4838_1_924 p) (ec53995_4838_1_1186 p)) (ec53995_4838_1_402 p)))

private theorem ec53995_4838_1_1270 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) ec53995_4838_1_993 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_897 ec53995_4838_1_993) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_897 ec53995_4838_1_993 Bool.true Bool.true (ec53995_4838_1_1257 p)

private theorem ec53995_4838_1_1271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_537 p) (ec53995_4838_1_270 p η)) (Nat.add ec53995_4838_1_393 ec53995_4838_1_456) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1123 p η (ec53995_4838_1_537 p) (ec53995_4838_1_270 p η) ec53995_4838_1_393 ec53995_4838_1_456 (ec53995_4838_1_1231 p η) (ec53995_4838_1_1108 p η ec53995_4838_1_101 (ec53995_4838_1_270 p η) (ec53995_4838_1_938 p η) (ec53995_4838_1_1216 p η))

private theorem ec53995_4838_1_1272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_298 p η) (ec53995_4838_1_111 p)) (Nat.add ec53995_4838_1_659 ec53995_4838_1_518) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1091 p η (ec53995_4838_1_298 p η) (ec53995_4838_1_111 p) ec53995_4838_1_659 ec53995_4838_1_518 (ec53995_4838_1_1085 p η ec53995_4838_1_341 (ec53995_4838_1_298 p η) (ec53995_4838_1_1008 p) (ec53995_4838_1_1195 p η)) (ec53995_4838_1_1085 p η ec53995_4838_1_2 (ec53995_4838_1_111 p) ec53995_4838_1_214 (ec53995_4838_1_1235 p η))

private theorem ec53995_4838_1_1273 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_641 (Nat.add ec53995_4838_1_207 ec53995_4838_1_250) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4838_1_641 ec53995_4838_1_144 ec53995_4838_1_88 ec53995_4838_1_207 ec53995_4838_1_250 (ec53995_4838_1_658 ec53995_4838_1_73 ec53995_4838_1_161 (nat_lit 3519) (ec53995_4838_1_642 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_4838_1_985)) (ec53995_4838_1_661 ec53995_4838_1_34 ec53995_4838_1_231 (nat_lit 256) (ec53995_4838_1_644 ec53995_4838_1_22 ec53995_4838_1_34 ec53995_4838_1_225 ec53995_4838_1_931)) ec53995_4838_1_1265

private theorem ec53995_4838_1_1274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_481 (ec53995_4838_1_1133 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_481 (ec53995_4838_1_646 p η) (ec53995_4838_1_1133 p η) (ec53995_4838_1_1244 p η)

private theorem ec53995_4838_1_1275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_646 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_481) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_481 (ec53995_4838_1_646 p η) (ec53995_4838_1_1133 p η) (ec53995_4838_1_1244 p η)

private theorem ec53995_4838_1_1276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_646 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_481) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_481 (ec53995_4838_1_646 p η) (ec53995_4838_1_1133 p η) (ec53995_4838_1_1244 p η)

private theorem ec53995_4838_1_1277 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_641 ec53995_4838_1_465 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_641 (Nat.add ec53995_4838_1_427 ec53995_4838_1_465) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4838_1_641 ec53995_4838_1_427 ec53995_4838_1_465 Bool.true Bool.false ec53995_4838_1_1273

private theorem ec53995_4838_1_1278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_652 ec53995_4838_1_878) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1263 p η (ec53995_4838_1_1150 p η)

private theorem ec53995_4838_1_1279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_406 p) (ec53995_4838_1_162 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_591 ec53995_4838_1_623) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1093 p η (ec53995_4838_1_406 p) (ec53995_4838_1_162 p) ec53995_4838_1_591 ec53995_4838_1_623 (ec53995_4838_1_1086 p η ec53995_4838_1_201 (ec53995_4838_1_406 p) (ec53995_4838_1_860 p) (ec53995_4838_1_1224 p η)) (ec53995_4838_1_1089 p η (ec53995_4838_1_112 p) ec53995_4838_1_616 (nat_lit 402) (ec53995_4838_1_1223 p η))

private theorem ec53995_4838_1_1280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_591 ec53995_4838_1_623) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1279 p η (ec53995_4838_1_315 p)

private theorem ec53995_4838_1_1281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53995_4838_1_641 (Nat.add ec53995_4838_1_427 ec53995_4838_1_465) (Bool.or Bool.true Bool.false) :=
  ec53995_4838_1_1277 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4838_1_641 ec53995_4838_1_421 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4838_1_641 ec53995_4838_1_34 ec53995_4838_1_188 ec53995_4838_1_200 ec53995_4838_1_254 (ec53995_4838_1_642 ec53995_4838_1_22 ec53995_4838_1_34 ec53995_4838_1_225 ec53995_4838_1_931) (ec53995_4838_1_644 ec53995_4838_1_57 ec53995_4838_1_188 ec53995_4838_1_353 ec53995_4838_1_651) ec53995_4838_1_336))

private theorem ec53995_4838_1_1282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_614 ec53995_4838_1_696) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1249 p ((ec53995_4838_1_486 p).2.2.2.2.2.2.2.2.2.2.1 ((ec53995_4838_1_486 p).1 (ec53995_4838_1_1171 p) ((ec53995_4838_1_311 p).1 (ec53995_4838_1_1146 p))))

private theorem ec53995_4838_1_1283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53995_4838_1_953) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1088 p η ec53995_4838_1_953 Bool.false (nat_lit 3276799) (ec53995_4838_1_1278 p η)

private theorem ec53995_4838_1_1284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_398 p) ec53995_4838_1_752 → @LT.lt Real Real.instLT (ec53995_4838_1_567 p) (ec53995_4838_1_398 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_834 ec53995_4838_1_752) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1167 p η (ec53995_4838_1_567 p) (ec53995_4838_1_398 p) ec53995_4838_1_834 ec53995_4838_1_752 (ec53995_4838_1_1268 p η)

private theorem ec53995_4838_1_1285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53995_4838_1_857) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1088 p η ec53995_4838_1_857 Bool.false (nat_lit 3276799) (ec53995_4838_1_1280 p η)

private theorem ec53995_4838_1_1286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_451 p η)) (Nat.mul (nat_lit 2) ec53995_4838_1_530) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44) ec53995_4838_1_346 (Nat.add (Nat.add ec53995_4838_1_1014 ec53995_4838_1_1029) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec53995_4838_1_530) (Nat.add ec53995_4838_1_393 ec53995_4838_1_456))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) (Nat.add ec53995_4838_1_1014 ec53995_4838_1_1029) Bool.true → @LT.lt Real Real.instLT (ec53995_4838_1_667 p η) (ec53995_4838_1_451 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) (Nat.add ec53995_4838_1_1014 ec53995_4838_1_1029) (ec53995_4838_1_667 p η) (ec53995_4838_1_451 p η) (Nat.add ec53995_4838_1_393 ec53995_4838_1_456) (Nat.mul (nat_lit 2) ec53995_4838_1_530) (ec53995_4838_1_1271 p η)

private theorem ec53995_4838_1_1287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.mul (Nat.succ (nat_lit 819199)) ec53995_4838_1_875) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1062 p ec53995_4838_1_875 Bool.false (nat_lit 819199) (ec53995_4838_1_1282 p)

private theorem ec53995_4838_1_1288 :
    @LT.lt Real Real.instLT ec53995_4838_1_144 ec53995_4838_1_238 :=
  ec53995_4838_1_158 ec53995_4838_1_574 ec53995_4838_1_715 ec53995_4838_1_144 ec53995_4838_1_238 ec53995_4838_1_223 ec53995_4838_1_304 (ec53995_4838_1_661 ec53995_4838_1_73 ec53995_4838_1_178 (nat_lit 3519) (ec53995_4838_1_644 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53995_4838_1_985)) (ec53995_4838_1_658 ec53995_4838_1_188 ec53995_4838_1_251 (nat_lit 256) (ec53995_4838_1_642 ec53995_4838_1_57 ec53995_4838_1_188 ec53995_4838_1_353 ec53995_4838_1_651)) (nat_lit 0) ((by decide +kernel)) ec53995_4838_1_1281

private theorem ec53995_4838_1_1289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (Nat.add (Nat.add ec53995_4838_1_1103 ec53995_4838_1_1140) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec53995_4838_1_562) ec53995_4838_1_638)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)) (Nat.add ec53995_4838_1_1103 ec53995_4838_1_1140) s → @LE.le Real Real.instLE (ec53995_4838_1_373 p) (ec53995_4838_1_103 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η) (Nat.add ec53995_4838_1_1103 ec53995_4838_1_1140) (ec53995_4838_1_373 p) (ec53995_4838_1_103 p) ec53995_4838_1_638 (Nat.mul (nat_lit 4) ec53995_4838_1_562) (ec53995_4838_1_1214 p η) (ec53995_4838_1_1094 p η (ec53995_4838_1_39 p) ec53995_4838_1_562 (nat_lit 4) (ec53995_4838_1_1086 p η ec53995_4838_1_116 (ec53995_4838_1_39 p) (ec53995_4838_1_692 p) (ec53995_4838_1_1232 p η)))

private theorem ec53995_4838_1_1290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (Nat.add (Nat.add ec53995_4838_1_1103 ec53995_4838_1_1140) (Nat.mul (Nat.succ (nat_lit 819199)) (Nat.add (Nat.mul (nat_lit 4) ec53995_4838_1_562) ec53995_4838_1_638)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)) (Nat.add ec53995_4838_1_1103 ec53995_4838_1_1140) s → @LE.le Real Real.instLE (ec53995_4838_1_373 p) (ec53995_4838_1_103 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1289 p η (nat_lit 819199)

private theorem ec53995_4838_1_1291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)) (Nat.add ec53995_4838_1_1103 ec53995_4838_1_1140) s → @LE.le Real Real.instLE (ec53995_4838_1_373 p) (ec53995_4838_1_103 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1290 p η ((by decide +kernel))

private theorem ec53995_4838_1_1292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 181309136790747561940746240) ec53995_4838_1_448 (ec53995_4838_1_1078 p η)) (Nat.add ec53995_4838_1_1103 ec53995_4838_1_1140) Bool.true → @LE.le Real Real.instLE (ec53995_4838_1_373 p) (ec53995_4838_1_103 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1291 p η Bool.true

private theorem ec53995_4838_1_1293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_537 p) ec53995_4838_1_827 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p)) (Nat.add ec53995_4838_1_819 ec53995_4838_1_827) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1160 p η (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p) ec53995_4838_1_819 ec53995_4838_1_827 (ec53995_4838_1_1276 p η)

private theorem ec53995_4838_1_1294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_680 p η) ec53995_4838_1_902 → @Eq Real (ec53995_4838_1_646 p η) (ec53995_4838_1_680 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_818 ec53995_4838_1_902) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1166 p η (ec53995_4838_1_646 p η) (ec53995_4838_1_680 p η) ec53995_4838_1_818 ec53995_4838_1_902 (ec53995_4838_1_1275 p η)

private theorem ec53995_4838_1_1295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_872 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_864 ec53995_4838_1_872) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_864 ec53995_4838_1_872 Bool.false Bool.false (ec53995_4838_1_1285 p η)

private theorem ec53995_4838_1_1296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1083 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_373 p) ec53995_4838_1_119) (Nat.add ec53995_4838_1_638 ec53995_4838_1_504) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1091 p η (ec53995_4838_1_373 p) ec53995_4838_1_119 ec53995_4838_1_638 ec53995_4838_1_504 (ec53995_4838_1_1214 p η) (ec53995_4838_1_1102 p η (nat_lit 1048576) (ec53995_4838_1_1237 p η))

private theorem ec53995_4838_1_1297 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT ec53995_4838_1_128 (ec53995_4838_1_373 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_500 ec53995_4838_1_638) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1096 p η ec53995_4838_1_128 (ec53995_4838_1_373 p) ec53995_4838_1_500 ec53995_4838_1_638 (ec53995_4838_1_1094 p η ec53995_4838_1_73 ec53995_4838_1_483 (nat_lit 18446744073709551616) (ec53995_4838_1_1086 p η (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 181309136790747561940746240)) (ec53995_4838_1_1236 p η))) (ec53995_4838_1_1214 p η)

private theorem ec53995_4838_1_1298 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p)) (Nat.add ec53995_4838_1_362 ec53995_4838_1_393) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1123 p η (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p) ec53995_4838_1_362 ec53995_4838_1_393 (ec53995_4838_1_1108 p η (nat_lit 1) (ec53995_4838_1_646 p η) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec53995_4838_1_1230 p η)) (ec53995_4838_1_1231 p η)

private theorem ec53995_4838_1_1299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p)) (Nat.add ec53995_4838_1_367 ec53995_4838_1_390) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1116 p η (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p) ec53995_4838_1_367 ec53995_4838_1_390 (ec53995_4838_1_1107 p η (nat_lit 1) (ec53995_4838_1_646 p η) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) (ec53995_4838_1_1229 p η)) (ec53995_4838_1_1107 p η ec53995_4838_1_30 (ec53995_4838_1_537 p) (ec53995_4838_1_688 p η) (ec53995_4838_1_1226 p η))

private theorem ec53995_4838_1_1300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) ec53995_4838_1_981 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_888 ec53995_4838_1_981) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1065 p ec53995_4838_1_888 ec53995_4838_1_981 Bool.false Bool.true (ec53995_4838_1_1287 p)

private theorem ec53995_4838_1_1301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_373 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_461) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_461 (ec53995_4838_1_373 p) (ec53995_4838_1_1131 p η) (ec53995_4838_1_1274 p η)

private theorem ec53995_4838_1_1302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_461 (ec53995_4838_1_1131 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_461 (ec53995_4838_1_373 p) (ec53995_4838_1_1131 p η) (ec53995_4838_1_1274 p η)

private theorem ec53995_4838_1_1303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_373 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_461) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_461 (ec53995_4838_1_373 p) (ec53995_4838_1_1131 p η) (ec53995_4838_1_1274 p η)

private theorem ec53995_4838_1_1304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_117 p) (ec53995_4838_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_576 ec53995_4838_1_558) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1093 p η (ec53995_4838_1_117 p) (ec53995_4838_1_39 p) ec53995_4838_1_576 ec53995_4838_1_558 (ec53995_4838_1_1086 p η ec53995_4838_1_149 (ec53995_4838_1_117 p) (ec53995_4838_1_792 p) (ec53995_4838_1_1228 p η)) (ec53995_4838_1_1085 p η ec53995_4838_1_116 (ec53995_4838_1_39 p) (ec53995_4838_1_692 p) (ec53995_4838_1_1232 p η))

private theorem ec53995_4838_1_1305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_576 ec53995_4838_1_558) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1304 p η (ec53995_4838_1_89 p)

private theorem ec53995_4838_1_1306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_672 p) (Nat.add ec53995_4838_1_207 ec53995_4838_1_250) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_672 p) ec53995_4838_1_144 ec53995_4838_1_238 ec53995_4838_1_207 ec53995_4838_1_250 (ec53995_4838_1_684 p ec53995_4838_1_73 ec53995_4838_1_161 (nat_lit 3519) (ec53995_4838_1_682 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4838_1_1000 p))) (ec53995_4838_1_687 p ec53995_4838_1_188 ec53995_4838_1_231 (nat_lit 256) (ec53995_4838_1_677 p ec53995_4838_1_22 ec53995_4838_1_188 ec53995_4838_1_225 (ec53995_4838_1_946 p))) ec53995_4838_1_1288

private theorem ec53995_4838_1_1307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_672 p) ec53995_4838_1_465 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_672 p) (Nat.add ec53995_4838_1_427 ec53995_4838_1_465) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_672 p) ec53995_4838_1_427 ec53995_4838_1_465 Bool.true Bool.false (ec53995_4838_1_1306 p)

private theorem ec53995_4838_1_1308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53995_4838_1_829) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1088 p η ec53995_4838_1_829 Bool.false (nat_lit 3276799) (ec53995_4838_1_1305 p η)

private theorem ec53995_4838_1_1309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (ec53995_4838_1_458 p η) (ec53995_4838_1_399 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_699 ec53995_4838_1_849) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1095 p η (ec53995_4838_1_458 p η) (ec53995_4838_1_399 p η) ec53995_4838_1_699 ec53995_4838_1_849 (ec53995_4838_1_1086 p η ec53995_4838_1_380 (ec53995_4838_1_458 p η) (ec53995_4838_1_1069 p η) (ec53995_4838_1_1175 p η)) (ec53995_4838_1_1272 p η)

private theorem ec53995_4838_1_1310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (ec53995_4838_1_111 p) (ec53995_4838_1_117 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_497 ec53995_4838_1_584) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1095 p η (ec53995_4838_1_111 p) (ec53995_4838_1_117 p) ec53995_4838_1_497 ec53995_4838_1_584 (ec53995_4838_1_1086 p η ec53995_4838_1_2 (ec53995_4838_1_111 p) ec53995_4838_1_214 (ec53995_4838_1_1235 p η)) (ec53995_4838_1_1085 p η ec53995_4838_1_149 (ec53995_4838_1_117 p) (ec53995_4838_1_792 p) (ec53995_4838_1_1228 p η))

private theorem ec53995_4838_1_1311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) ec53995_4838_1_119 ec53995_4838_1_657 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_373 p) ec53995_4838_1_119) (Nat.add ec53995_4838_1_812 ec53995_4838_1_657) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1160 p η (ec53995_4838_1_373 p) ec53995_4838_1_119 ec53995_4838_1_812 ec53995_4838_1_657 (ec53995_4838_1_1301 p η)

private theorem ec53995_4838_1_1312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_431 p) ec53995_4838_1_798 → @Eq Real (ec53995_4838_1_431 p) (ec53995_4838_1_373 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_810 ec53995_4838_1_798) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1163 p η (ec53995_4838_1_373 p) (ec53995_4838_1_431 p) ec53995_4838_1_810 ec53995_4838_1_798 (ec53995_4838_1_1303 p η)

private theorem ec53995_4838_1_1313 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_900 ec53995_4838_1_817) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_900 ec53995_4838_1_817 Bool.false Bool.false (ec53995_4838_1_1025 p ec53995_4838_1_890 Bool.false (nat_lit 313599) (ec53995_4838_1_1027 p ec53995_4838_1_232 ec53995_4838_1_34 ec53995_4838_1_820 ec53995_4838_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4838_1_1017 p) ec53995_4838_1_70 ec53995_4838_1_35 ec53995_4838_1_590 ec53995_4838_1_494 (ec53995_4838_1_1026 p ec53995_4838_1_33 ec53995_4838_1_579 (nat_lit 6) (ec53995_4838_1_1018 p ec53995_4838_1_295 ec53995_4838_1_33 (ec53995_4838_1_942 p) (ec53995_4838_1_1174 p))) (ec53995_4838_1_1018 p ec53995_4838_1_183 ec53995_4838_1_35 (ec53995_4838_1_782 p) (ec53995_4838_1_1192 p))) (ec53995_4838_1_1016 p ec53995_4838_1_24 ec53995_4838_1_34 ec53995_4838_1_222 (ec53995_4838_1_1203 p)) ec53995_4838_1_243)) (ec53995_4838_1_1025 p ec53995_4838_1_797 Bool.false (nat_lit 313599) (ec53995_4838_1_1027 p ec53995_4838_1_65 ec53995_4838_1_35 ec53995_4838_1_553 ec53995_4838_1_499 (ec53995_4838_1_1026 p ec53995_4838_1_36 ec53995_4838_1_534 (nat_lit 6) (ec53995_4838_1_1018 p ec53995_4838_1_233 ec53995_4838_1_36 (ec53995_4838_1_848 p) (ec53995_4838_1_1185 p))) (ec53995_4838_1_1016 p ec53995_4838_1_183 ec53995_4838_1_35 (ec53995_4838_1_782 p) (ec53995_4838_1_1192 p)) ec53995_4838_1_137))

private theorem ec53995_4838_1_1314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_980 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_839 ec53995_4838_1_980) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_839 ec53995_4838_1_980 Bool.false Bool.false (ec53995_4838_1_1308 p η)

private theorem ec53995_4838_1_1315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_426 (ec53995_4838_1_1126 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_426 (ec53995_4838_1_431 p) (ec53995_4838_1_1126 p η) (ec53995_4838_1_1302 p η)

private theorem ec53995_4838_1_1316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_431 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_426) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_426 (ec53995_4838_1_431 p) (ec53995_4838_1_1126 p η) (ec53995_4838_1_1302 p η)

private theorem ec53995_4838_1_1317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_431 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_426) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_426 (ec53995_4838_1_431 p) (ec53995_4838_1_1126 p η) (ec53995_4838_1_1302 p η)

private theorem ec53995_4838_1_1318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_867 p η) (ec53995_4838_1_851 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_569 ec53995_4838_1_632) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1124 p η (ec53995_4838_1_867 p η) (ec53995_4838_1_851 p η) ec53995_4838_1_569 ec53995_4838_1_632 (ec53995_4838_1_1105 p η ec53995_4838_1_321 (ec53995_4838_1_867 p η) (ec53995_4838_1_1072 p η) (ec53995_4838_1_1113 p η)) (ec53995_4838_1_1298 p η)

private theorem ec53995_4838_1_1319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_867 p η) (ec53995_4838_1_851 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_585 ec53995_4838_1_634) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1115 p η (ec53995_4838_1_867 p η) (ec53995_4838_1_851 p η) ec53995_4838_1_585 ec53995_4838_1_634 (ec53995_4838_1_1110 p η ec53995_4838_1_324 (ec53995_4838_1_867 p η) (ec53995_4838_1_1071 p η) (ec53995_4838_1_1106 p η)) (ec53995_4838_1_1299 p η)

private theorem ec53995_4838_1_1320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_672 p) (Nat.add ec53995_4838_1_427 ec53995_4838_1_465) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1307 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_672 p) ec53995_4838_1_421 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_672 p) ec53995_4838_1_188 (ec53995_4838_1_94 p) ec53995_4838_1_200 ec53995_4838_1_254 (ec53995_4838_1_682 p ec53995_4838_1_22 ec53995_4838_1_188 ec53995_4838_1_225 (ec53995_4838_1_946 p)) (ec53995_4838_1_677 p ec53995_4838_1_57 (ec53995_4838_1_94 p) ec53995_4838_1_440 (ec53995_4838_1_674 p)) (ec53995_4838_1_1144 p)))

private theorem ec53995_4838_1_1321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_699 ec53995_4838_1_849) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1309 p η (ec53995_4838_1_1173 p η)

private theorem ec53995_4838_1_1322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_569 ec53995_4838_1_632) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1318 p η (ec53995_4838_1_855 p η)

private theorem ec53995_4838_1_1323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_585 ec53995_4838_1_634) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1319 p η (ec53995_4838_1_855 p η)

private theorem ec53995_4838_1_1324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_497 ec53995_4838_1_584) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1310 p η (ec53995_4838_1_1172 p)

private theorem ec53995_4838_1_1325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT (ec53995_4838_1_431 p) (ec53995_4838_1_689 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_626 ec53995_4838_1_868) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1096 p η (ec53995_4838_1_431 p) (ec53995_4838_1_689 p η) ec53995_4838_1_626 ec53995_4838_1_868 (ec53995_4838_1_1086 p η ec53995_4838_1_300 (ec53995_4838_1_431 p) (ec53995_4838_1_954 p) (ec53995_4838_1_1213 p η)) (ec53995_4838_1_1248 p η)

private theorem ec53995_4838_1_1326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53995_4838_1_935) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1088 p η ec53995_4838_1_935 Bool.false (nat_lit 3276799) (ec53995_4838_1_1321 p η)

private theorem ec53995_4838_1_1327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.mul (Nat.succ (nat_lit 1)) ec53995_4838_1_859) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1120 p η ec53995_4838_1_859 Bool.false (nat_lit 1) (ec53995_4838_1_1323 p η)

private theorem ec53995_4838_1_1328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4838_1_144 (ec53995_4838_1_167 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_158 (ec53995_4838_1_603 p) ec53995_4838_1_715 ec53995_4838_1_144 (ec53995_4838_1_167 p) ec53995_4838_1_223 ec53995_4838_1_304 (ec53995_4838_1_687 p ec53995_4838_1_73 ec53995_4838_1_178 (nat_lit 3519) (ec53995_4838_1_677 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4838_1_1000 p))) (ec53995_4838_1_684 p (ec53995_4838_1_94 p) ec53995_4838_1_251 (nat_lit 256) (ec53995_4838_1_682 p ec53995_4838_1_57 (ec53995_4838_1_94 p) ec53995_4838_1_440 (ec53995_4838_1_674 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_4838_1_1320 p)

private theorem ec53995_4838_1_1329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) ec53995_4838_1_835 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_858 ec53995_4838_1_835) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1114 p η ec53995_4838_1_858 ec53995_4838_1_835 Bool.false Bool.false (ec53995_4838_1_1322 p η)

private theorem ec53995_4838_1_1330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53995_4838_1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1088 p η ec53995_4838_1_808 Bool.false (nat_lit 3276799) (ec53995_4838_1_1324 p η)

private theorem ec53995_4838_1_1331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44) ec53995_4838_1_346 (Nat.add (Nat.add ec53995_4838_1_1014 ec53995_4838_1_1029) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec53995_4838_1_530) (Nat.add ec53995_4838_1_393 ec53995_4838_1_456))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) (Nat.add ec53995_4838_1_1014 ec53995_4838_1_1029) Bool.true → @LT.lt Real Real.instLT (ec53995_4838_1_667 p η) (ec53995_4838_1_451 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1286 p η (ec53995_4838_1_1121 p η (ec53995_4838_1_418 p η) ec53995_4838_1_530 (nat_lit 2) (ec53995_4838_1_1105 p η ec53995_4838_1_246 (ec53995_4838_1_418 p η) (ec53995_4838_1_1033 p η) (ec53995_4838_1_1191 p η)))

private theorem ec53995_4838_1_1332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44) ec53995_4838_1_346 (Nat.add (Nat.add ec53995_4838_1_1014 ec53995_4838_1_1029) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec53995_4838_1_530) (Nat.add ec53995_4838_1_393 ec53995_4838_1_456))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) (Nat.add ec53995_4838_1_1014 ec53995_4838_1_1029) Bool.true → @LT.lt Real Real.instLT (ec53995_4838_1_667 p η) (ec53995_4838_1_451 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1331 p η (nat_lit 0)

private theorem ec53995_4838_1_1333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) (Nat.add ec53995_4838_1_1014 ec53995_4838_1_1029) Bool.true → @LT.lt Real Real.instLT (ec53995_4838_1_667 p η) (ec53995_4838_1_451 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1332 p η ((by decide +kernel))

private theorem ec53995_4838_1_1334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_908 ec53995_4838_1_487) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1258 p (ec53995_4838_1_1062 p ec53995_4838_1_443 Bool.true (nat_lit 11322150343841077421096959) (ec53995_4838_1_1059 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_73 (nat_lit 0) ec53995_4838_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4838_1_1058 p)) (ec53995_4838_1_1218 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_4838_1_1335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_689 p η) ec53995_4838_1_929 → @LE.le Real Real.instLE (ec53995_4838_1_431 p) (ec53995_4838_1_689 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_800 ec53995_4838_1_929) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1168 p η (ec53995_4838_1_431 p) (ec53995_4838_1_689 p η) ec53995_4838_1_800 ec53995_4838_1_929 (ec53995_4838_1_1317 p η)

private theorem ec53995_4838_1_1336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_387 (ec53995_4838_1_1101 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_387 (ec53995_4838_1_112 p) (ec53995_4838_1_1101 p η) (ec53995_4838_1_1315 p η)

private theorem ec53995_4838_1_1337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_387) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_387 (ec53995_4838_1_112 p) (ec53995_4838_1_1101 p η) (ec53995_4838_1_1315 p η)

private theorem ec53995_4838_1_1338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_387) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_387 (ec53995_4838_1_112 p) (ec53995_4838_1_1101 p η) (ec53995_4838_1_1315 p η)

private theorem ec53995_4838_1_1339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_650 p) (Nat.add ec53995_4838_1_207 ec53995_4838_1_290) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_650 p) ec53995_4838_1_144 (ec53995_4838_1_167 p) ec53995_4838_1_207 ec53995_4838_1_290 (ec53995_4838_1_663 p ec53995_4838_1_73 ec53995_4838_1_161 (nat_lit 3519) (ec53995_4838_1_647 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4838_1_987 p))) (ec53995_4838_1_655 p (ec53995_4838_1_94 p) ec53995_4838_1_254 (nat_lit 256) (ec53995_4838_1_645 p ec53995_4838_1_57 (ec53995_4838_1_94 p) (ec53995_4838_1_385 p) (ec53995_4838_1_648 p))) (ec53995_4838_1_1328 p)

private theorem ec53995_4838_1_1340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_941 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_940 ec53995_4838_1_941) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_940 ec53995_4838_1_941 Bool.false Bool.true (ec53995_4838_1_1326 p η)

private theorem ec53995_4838_1_1341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_650 p) ec53995_4838_1_463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_650 p) (Nat.add ec53995_4838_1_447 ec53995_4838_1_463) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_650 p) ec53995_4838_1_447 ec53995_4838_1_463 Bool.true Bool.false (ec53995_4838_1_1339 p)

private theorem ec53995_4838_1_1342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT ec53995_4838_1_384 ec53995_4838_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_545 ec53995_4838_1_502) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1096 p η ec53995_4838_1_384 ec53995_4838_1_127 ec53995_4838_1_545 ec53995_4838_1_502 (ec53995_4838_1_1094 p η ec53995_4838_1_363 ec53995_4838_1_523 (nat_lit 100) (ec53995_4838_1_1086 p η ec53995_4838_1_53 ec53995_4838_1_363 (ec53995_4838_1_379 p) (ec53995_4838_1_1234 p η))) (ec53995_4838_1_1102 p η (nat_lit 70) (ec53995_4838_1_1237 p η))

private theorem ec53995_4838_1_1343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_545 ec53995_4838_1_502) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1342 p η OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53995_4838_1_1344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) ec53995_4838_1_1003 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_949 ec53995_4838_1_1003) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1065 p ec53995_4838_1_949 ec53995_4838_1_1003 Bool.true Bool.true (ec53995_4838_1_1334 p)

private theorem ec53995_4838_1_1345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT (ec53995_4838_1_439 p) (ec53995_4838_1_515 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_700 ec53995_4838_1_841) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1096 p η (ec53995_4838_1_439 p) (ec53995_4838_1_515 p) ec53995_4838_1_700 ec53995_4838_1_841 (ec53995_4838_1_1094 p η (ec53995_4838_1_408 p) ec53995_4838_1_675 (nat_lit 65536) (ec53995_4838_1_1086 p η ec53995_4838_1_361 (ec53995_4838_1_408 p) (ec53995_4838_1_1039 p η) (ec53995_4838_1_1188 p η))) (ec53995_4838_1_1296 p η)

private theorem ec53995_4838_1_1346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_700 ec53995_4838_1_841) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1345 p η (ec53995_4838_1_589 p)

private theorem ec53995_4838_1_1347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ (nat_lit 65535)) ec53995_4838_1_795) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1088 p η ec53995_4838_1_795 Bool.true (nat_lit 65535) (ec53995_4838_1_1343 p η)

private theorem ec53995_4838_1_1348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec53995_4838_1_112 p))) (Nat.mul (nat_lit 50) ec53995_4838_1_787) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1161 p η (ec53995_4838_1_112 p) ec53995_4838_1_787 (nat_lit 50) (ec53995_4838_1_1338 p η)

private theorem ec53995_4838_1_1349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ (nat_lit 402)) ec53995_4838_1_934) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1088 p η ec53995_4838_1_934 Bool.true (nat_lit 402) (ec53995_4838_1_1346 p η)

private theorem ec53995_4838_1_1350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_4 η) ec53995_4838_1_854 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_112 p) (ec53995_4838_1_4 η)) (Nat.add ec53995_4838_1_793 ec53995_4838_1_854) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1160 p η (ec53995_4838_1_112 p) (ec53995_4838_1_4 η) ec53995_4838_1_793 ec53995_4838_1_854 (ec53995_4838_1_1337 p η)

private theorem ec53995_4838_1_1351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_289 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_365) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_365 (ec53995_4838_1_289 p η) (ec53995_4838_1_1081 p η) (ec53995_4838_1_1336 p η)

private theorem ec53995_4838_1_1352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_289 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_365) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_365 (ec53995_4838_1_289 p η) (ec53995_4838_1_1081 p η) (ec53995_4838_1_1336 p η)

private theorem ec53995_4838_1_1353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_365 (ec53995_4838_1_1081 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_365 (ec53995_4838_1_289 p η) (ec53995_4838_1_1081 p η) (ec53995_4838_1_1336 p η)

private theorem ec53995_4838_1_1354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_650 p) (Nat.add ec53995_4838_1_447 ec53995_4838_1_463) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1341 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4838_1_650 p) ec53995_4838_1_419 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_650 p) (ec53995_4838_1_94 p) (ec53995_4838_1_112 p) ec53995_4838_1_251 ec53995_4838_1_231 (ec53995_4838_1_647 p ec53995_4838_1_57 (ec53995_4838_1_94 p) (ec53995_4838_1_385 p) (ec53995_4838_1_648 p)) (ec53995_4838_1_645 p ec53995_4838_1_22 (ec53995_4838_1_112 p) ec53995_4838_1_225 (ec53995_4838_1_930 p)) (ec53995_4838_1_1147 p)))

private theorem ec53995_4838_1_1355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_646 p η) (ec53995_4838_1_680 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_364 ec53995_4838_1_707) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1115 p η (ec53995_4838_1_646 p η) (ec53995_4838_1_680 p η) ec53995_4838_1_364 ec53995_4838_1_707 (ec53995_4838_1_1110 p η (nat_lit 1) (ec53995_4838_1_646 p η) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) (ec53995_4838_1_1229 p η)) (ec53995_4838_1_1260 p η)

private theorem ec53995_4838_1_1356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_646 p η) (ec53995_4838_1_680 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_366 ec53995_4838_1_708) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1124 p η (ec53995_4838_1_646 p η) (ec53995_4838_1_680 p η) ec53995_4838_1_366 ec53995_4838_1_708 (ec53995_4838_1_1105 p η (nat_lit 1) (ec53995_4838_1_646 p η) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec53995_4838_1_1230 p η)) (ec53995_4838_1_1259 p η)

private theorem ec53995_4838_1_1357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_939 ec53995_4838_1_822) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_939 ec53995_4838_1_822 Bool.true Bool.false (ec53995_4838_1_1349 p η)

private theorem ec53995_4838_1_1358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_794 ec53995_4838_1_729) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1065 p ec53995_4838_1_794 ec53995_4838_1_729 Bool.false Bool.false (ec53995_4838_1_1062 p ec53995_4838_1_773 Bool.false (nat_lit 819199) (ec53995_4838_1_1067 p (ec53995_4838_1_409 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53995_4838_1_112 p)) ec53995_4838_1_457 ec53995_4838_1_544 (ec53995_4838_1_1054 p ec53995_4838_1_63 (ec53995_4838_1_409 p) (ec53995_4838_1_377 p) (ec53995_4838_1_1208 p)) (ec53995_4838_1_1064 p (ec53995_4838_1_112 p) ec53995_4838_1_529 (nat_lit 200) (ec53995_4838_1_1056 p ec53995_4838_1_195 (ec53995_4838_1_112 p) (ec53995_4838_1_903 p) (ec53995_4838_1_1193 p))) (ec53995_4838_1_311 p).2.1)) (ec53995_4838_1_1240 p)

private theorem ec53995_4838_1_1359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_408 p) ec53995_4838_1_846 → @Eq Real (ec53995_4838_1_408 p) (ec53995_4838_1_182 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_796 ec53995_4838_1_846) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1163 p η (ec53995_4838_1_182 p) (ec53995_4838_1_408 p) ec53995_4838_1_796 ec53995_4838_1_846 (ec53995_4838_1_1348 p η)

private theorem ec53995_4838_1_1360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4838_1_144 (ec53995_4838_1_172 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_158 (ec53995_4838_1_571 p) (Nat.add ec53995_4838_1_447 ec53995_4838_1_463) ec53995_4838_1_144 (ec53995_4838_1_172 p) ec53995_4838_1_223 (Nat.mul (nat_lit 256) ec53995_4838_1_200) (ec53995_4838_1_655 p ec53995_4838_1_73 ec53995_4838_1_178 (nat_lit 3519) (ec53995_4838_1_645 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53995_4838_1_987 p))) (ec53995_4838_1_663 p (ec53995_4838_1_112 p) ec53995_4838_1_200 (nat_lit 256) (ec53995_4838_1_647 p ec53995_4838_1_22 (ec53995_4838_1_112 p) ec53995_4838_1_225 (ec53995_4838_1_930 p))) (nat_lit 0) ((by decide +kernel)) (ec53995_4838_1_1354 p)

private theorem ec53995_4838_1_1361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_4838_1_289 p η))) (Nat.mul (nat_lit 65536) ec53995_4838_1_776) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1161 p η (ec53995_4838_1_289 p η) ec53995_4838_1_776 (nat_lit 65536) (ec53995_4838_1_1351 p η)

private theorem ec53995_4838_1_1362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) ec53995_4838_1_1044 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_926 ec53995_4838_1_1044) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1065 p ec53995_4838_1_926 ec53995_4838_1_1044 Bool.false Bool.true (ec53995_4838_1_1358 p)

private theorem ec53995_4838_1_1363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_757 ec53995_4838_1_951) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_757 ec53995_4838_1_951 Bool.true Bool.false (ec53995_4838_1_1025 p ec53995_4838_1_736 Bool.true (nat_lit 62346) (ec53995_4838_1_1023 p ec53995_4838_1_136 ec53995_4838_1_384 ec53995_4838_1_433 ec53995_4838_1_514 (ec53995_4838_1_1026 p ec53995_4838_1_73 ec53995_4838_1_386 (nat_lit 69) (ec53995_4838_1_1018 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63573772)) (ec53995_4838_1_1206 p))) (ec53995_4838_1_1047 p (nat_lit 100) (ec53995_4838_1_1198 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53995_4838_1_1267 p)

private theorem ec53995_4838_1_1364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_867 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_338) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_338 (ec53995_4838_1_867 p η) (ec53995_4838_1_1061 p η) (ec53995_4838_1_1353 p η)

private theorem ec53995_4838_1_1365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_867 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_338) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_338 (ec53995_4838_1_867 p η) (ec53995_4838_1_1061 p η) (ec53995_4838_1_1353 p η)

private theorem ec53995_4838_1_1366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_338 (ec53995_4838_1_1061 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_338 (ec53995_4838_1_867 p η) (ec53995_4838_1_1061 p η) (ec53995_4838_1_1353 p η)

private theorem ec53995_4838_1_1367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_364 ec53995_4838_1_707) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1355 p η (ec53995_4838_1_1176 p η)

private theorem ec53995_4838_1_1368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_366 ec53995_4838_1_708) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1356 p η (ec53995_4838_1_1176 p η)

private theorem ec53995_4838_1_1369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_785 ec53995_4838_1_816) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1262 p η (ec53995_4838_1_1120 p η ec53995_4838_1_803 Bool.false (nat_lit 1) (ec53995_4838_1_1115 p η (ec53995_4838_1_599 p η) (ec53995_4838_1_451 p η) ec53995_4838_1_511 ec53995_4838_1_552 (ec53995_4838_1_1110 p η ec53995_4838_1_199 (ec53995_4838_1_599 p η) (ec53995_4838_1_995 p η) (ec53995_4838_1_1201 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_1111 p η) (ec53995_4838_1_418 p η) ec53995_4838_1_522 (nat_lit 2) (ec53995_4838_1_1107 p η ec53995_4838_1_261 (ec53995_4838_1_418 p η) (ec53995_4838_1_1034 p η) (ec53995_4838_1_1190 p η))) (ec53995_4838_1_1042 p η)))

private theorem ec53995_4838_1_1370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_770 p) (Nat.add ec53995_4838_1_217 ec53995_4838_1_271) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_770 p) ec53995_4838_1_144 (ec53995_4838_1_172 p) ec53995_4838_1_217 ec53995_4838_1_271 (ec53995_4838_1_783 p ec53995_4838_1_73 ec53995_4838_1_168 (nat_lit 3519) (ec53995_4838_1_775 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756024)) (ec53995_4838_1_1038 p))) (ec53995_4838_1_786 p (ec53995_4838_1_112 p) ec53995_4838_1_221 (nat_lit 256) (ec53995_4838_1_779 p ec53995_4838_1_20 (ec53995_4838_1_112 p) ec53995_4838_1_224 (ec53995_4838_1_979 p))) (ec53995_4838_1_1360 p)

private theorem ec53995_4838_1_1371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_770 p) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_4838_1_414) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_784 p ec53995_4838_1_414 Bool.true (nat_lit 49) (ec53995_4838_1_1370 p)

private theorem ec53995_4838_1_1372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_770 p) ec53995_4838_1_491 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_770 p) (Nat.add ec53995_4838_1_469 ec53995_4838_1_491) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4838_1_770 p) ec53995_4838_1_469 ec53995_4838_1_491 Bool.true Bool.false (ec53995_4838_1_1371 p)

private theorem ec53995_4838_1_1373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.mul (Nat.succ (nat_lit 1)) ec53995_4838_1_837) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1120 p η ec53995_4838_1_837 Bool.false (nat_lit 1) (ec53995_4838_1_1367 p η)

private theorem ec53995_4838_1_1374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) ec53995_4838_1_877 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_945 ec53995_4838_1_877) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1118 p η ec53995_4838_1_945 ec53995_4838_1_877 Bool.false Bool.true (ec53995_4838_1_1369 p η)

private theorem ec53995_4838_1_1375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_805 ec53995_4838_1_974) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_805 ec53995_4838_1_974 Bool.false Bool.false (ec53995_4838_1_1025 p ec53995_4838_1_788 Bool.false (nat_lit 313599) (ec53995_4838_1_1027 p ec53995_4838_1_34 ec53995_4838_1_188 ec53995_4838_1_430 ec53995_4838_1_593 (ec53995_4838_1_1018 p ec53995_4838_1_24 ec53995_4838_1_34 ec53995_4838_1_222 (ec53995_4838_1_1203 p)) (ec53995_4838_1_1016 p ec53995_4838_1_326 ec53995_4838_1_188 (ec53995_4838_1_964 p) (ec53995_4838_1_1136 p)) ec53995_4838_1_336)) (ec53995_4838_1_1313 p)

private theorem ec53995_4838_1_1376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_270 p η) ec53995_4838_1_119) ec53995_4838_1_899 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_4838_1_289 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_270 p η) ec53995_4838_1_119) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_790 ec53995_4838_1_899) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1167 p η (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_4838_1_289 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_270 p η) ec53995_4838_1_119) ec53995_4838_1_790 ec53995_4838_1_899 (ec53995_4838_1_1361 p η)

private theorem ec53995_4838_1_1377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) ec53995_4838_1_749 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_845 ec53995_4838_1_749) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1118 p η ec53995_4838_1_845 ec53995_4838_1_749 Bool.false Bool.false (ec53995_4838_1_1373 p η)

private theorem ec53995_4838_1_1378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_112 p) (ec53995_4838_1_4 η)) (Nat.add ec53995_4838_1_793 ec53995_4838_1_854) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1350 p η (ec53995_4838_1_1156 p η ec53995_4838_1_598 (ec53995_4838_1_4 η) (ec53995_4838_1_1149 p η) (ec53995_4838_1_1155 p η))

private theorem ec53995_4838_1_1379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_770 p) (Nat.add ec53995_4838_1_469 ec53995_4838_1_491) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1372 p (ec53995_4838_1_784 p ec53995_4838_1_446 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4838_1_770 p) (ec53995_4838_1_182 p) (ec53995_4838_1_408 p) ec53995_4838_1_265 ec53995_4838_1_266 (ec53995_4838_1_783 p (ec53995_4838_1_112 p) ec53995_4838_1_230 (nat_lit 50) (ec53995_4838_1_775 p ec53995_4838_1_20 (ec53995_4838_1_112 p) ec53995_4838_1_224 (ec53995_4838_1_979 p))) (ec53995_4838_1_779 p ec53995_4838_1_60 (ec53995_4838_1_408 p) (ec53995_4838_1_382 p) (ec53995_4838_1_777 p)) (ec53995_4838_1_314 p)))

private theorem ec53995_4838_1_1380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_398 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_319) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_319 (ec53995_4838_1_398 p) (ec53995_4838_1_1040 p η) (ec53995_4838_1_1366 p η)

private theorem ec53995_4838_1_1381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_319) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_319 (ec53995_4838_1_398 p) (ec53995_4838_1_1040 p η) (ec53995_4838_1_1366 p η)

private theorem ec53995_4838_1_1382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_319 (ec53995_4838_1_1040 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_319 (ec53995_4838_1_398 p) (ec53995_4838_1_1040 p η) (ec53995_4838_1_1366 p η)

private theorem ec53995_4838_1_1383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_851 p η) ec53995_4838_1_955 → @Eq Real (ec53995_4838_1_867 p η) (ec53995_4838_1_851 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_760 ec53995_4838_1_955) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1166 p η (ec53995_4838_1_867 p η) (ec53995_4838_1_851 p η) ec53995_4838_1_760 ec53995_4838_1_955 (ec53995_4838_1_1365 p η)

private theorem ec53995_4838_1_1384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) ec53995_4838_1_1035 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_1028 ec53995_4838_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_1028 ec53995_4838_1_1035 Bool.false Bool.false (ec53995_4838_1_1375 p)

private theorem ec53995_4838_1_1385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_781 ec53995_4838_1_959) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1065 p ec53995_4838_1_781 ec53995_4838_1_959 Bool.true Bool.false (ec53995_4838_1_1062 p ec53995_4838_1_759 Bool.true (nat_lit 8191) (ec53995_4838_1_1059 p ec53995_4838_1_384 ec53995_4838_1_127 ec53995_4838_1_526 ec53995_4838_1_455 (ec53995_4838_1_1063 p ec53995_4838_1_363 ec53995_4838_1_506 (nat_lit 100) (ec53995_4838_1_1054 p ec53995_4838_1_176 ec53995_4838_1_363 (ec53995_4838_1_821 p) (ec53995_4838_1_1199 p))) (ec53995_4838_1_1073 p (nat_lit 70) (ec53995_4838_1_1218 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec53995_4838_1_1269 p)

private theorem ec53995_4838_1_1386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_718 ec53995_4838_1_762) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1266 p η (ec53995_4838_1_1124 p η (ec53995_4838_1_570 p η) (ec53995_4838_1_599 p η) ec53995_4838_1_472 ec53995_4838_1_510 (ec53995_4838_1_1105 p η ec53995_4838_1_154 (ec53995_4838_1_570 p η) (ec53995_4838_1_963 p η) (ec53995_4838_1_1210 p η)) (ec53995_4838_1_1108 p η ec53995_4838_1_191 (ec53995_4838_1_599 p η) (ec53995_4838_1_994 p η) (ec53995_4838_1_1200 p η)) (ec53995_4838_1_1178 p η))

private theorem ec53995_4838_1_1387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4838_1_123 (ec53995_4838_1_435 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 756024) ec53995_4838_1_110 (ec53995_4838_1_713 p) (Nat.add ec53995_4838_1_469 ec53995_4838_1_491) ec53995_4838_1_123 (ec53995_4838_1_435 p) (Nat.mul (nat_lit 87975) ec53995_4838_1_173) (Nat.mul (nat_lit 128) ec53995_4838_1_249) (ec53995_4838_1_786 p ec53995_4838_1_73 ec53995_4838_1_173 (nat_lit 87975) (ec53995_4838_1_779 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756024)) (ec53995_4838_1_1038 p))) (ec53995_4838_1_783 p (ec53995_4838_1_408 p) ec53995_4838_1_249 (nat_lit 128) (ec53995_4838_1_775 p ec53995_4838_1_60 (ec53995_4838_1_408 p) (ec53995_4838_1_382 p) (ec53995_4838_1_777 p))) (nat_lit 1) ((by decide +kernel)) (ec53995_4838_1_1379 p)

private theorem ec53995_4838_1_1388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) ec53995_4838_1_933 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_916 ec53995_4838_1_933) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1114 p η ec53995_4838_1_916 ec53995_4838_1_933 Bool.false Bool.true (ec53995_4838_1_1386 p η)

private theorem ec53995_4838_1_1389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_867 p η) ec53995_4838_1_761 → @LT.lt Real Real.instLT (ec53995_4838_1_398 p) (ec53995_4838_1_867 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_755 ec53995_4838_1_761) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1167 p η (ec53995_4838_1_398 p) (ec53995_4838_1_867 p η) ec53995_4838_1_755 ec53995_4838_1_761 (ec53995_4838_1_1380 p η)

private theorem ec53995_4838_1_1390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_418 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_309) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_309 (ec53995_4838_1_418 p η) (ec53995_4838_1_1006 p η) (ec53995_4838_1_1382 p η)

private theorem ec53995_4838_1_1391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_418 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_309) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_309 (ec53995_4838_1_418 p η) (ec53995_4838_1_1006 p η) (ec53995_4838_1_1382 p η)

private theorem ec53995_4838_1_1392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_309 (ec53995_4838_1_1006 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_309 (ec53995_4838_1_418 p η) (ec53995_4838_1_1006 p η) (ec53995_4838_1_1382 p η)

private theorem ec53995_4838_1_1393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) (Nat.add ec53995_4838_1_252 ec53995_4838_1_337) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_895 p ec53995_4838_1_123 (ec53995_4838_1_435 p) ec53995_4838_1_252 ec53995_4838_1_337 (ec53995_4838_1_892 p ec53995_4838_1_73 ec53995_4838_1_205 (nat_lit 87975) (ec53995_4838_1_885 p (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3856920)) (ec53995_4838_1_1132 p))) (ec53995_4838_1_889 p (ec53995_4838_1_408 p) ec53995_4838_1_325 (nat_lit 128) (ec53995_4838_1_883 p ec53995_4838_1_102 (ec53995_4838_1_408 p) ec53995_4838_1_702 (ec53995_4838_1_886 p))) (ec53995_4838_1_1387 p)

private theorem ec53995_4838_1_1394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) (Nat.mul (Nat.succ (nat_lit 9)) ec53995_4838_1_527) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_891 p ec53995_4838_1_527 Bool.true (nat_lit 9) (ec53995_4838_1_1393 p)

private theorem ec53995_4838_1_1395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_864 ec53995_4838_1_872) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1295 p η (ec53995_4838_1_1088 p η ec53995_4838_1_869 Bool.false (nat_lit 3276799) (ec53995_4838_1_1087 p η (ec53995_4838_1_373 p) (ec53995_4838_1_431 p) ec53995_4838_1_635 ec53995_4838_1_624 (ec53995_4838_1_1086 p η ec53995_4838_1_316 (ec53995_4838_1_373 p) (ec53995_4838_1_982 p) (ec53995_4838_1_1207 p η)) (ec53995_4838_1_1085 p η ec53995_4838_1_300 (ec53995_4838_1_431 p) (ec53995_4838_1_954 p) (ec53995_4838_1_1213 p η)) (ec53995_4838_1_402 p)))

private theorem ec53995_4838_1_1396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53995_4838_1_418 p η))) (Nat.mul (nat_lit 4) ec53995_4838_1_745) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1161 p η (ec53995_4838_1_418 p η) ec53995_4838_1_745 (nat_lit 4) (ec53995_4838_1_1391 p η)

private theorem ec53995_4838_1_1397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53995_4838_1_418 p η)) (Nat.mul (nat_lit 2) ec53995_4838_1_739) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1165 p η (ec53995_4838_1_418 p η) ec53995_4838_1_739 (nat_lit 2) (ec53995_4838_1_1390 p η)

private theorem ec53995_4838_1_1398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) ec53995_4838_1_313 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) (Nat.add ec53995_4838_1_564 ec53995_4838_1_313) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_894 p ec53995_4838_1_564 ec53995_4838_1_313 Bool.true Bool.true (ec53995_4838_1_1394 p)

private theorem ec53995_4838_1_1399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_258 (ec53995_4838_1_972 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_258 (ec53995_4838_1_599 p η) (ec53995_4838_1_972 p η) (ec53995_4838_1_1392 p η)

private theorem ec53995_4838_1_1400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_599 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_258) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_258 (ec53995_4838_1_599 p η) (ec53995_4838_1_972 p η) (ec53995_4838_1_1392 p η)

private theorem ec53995_4838_1_1401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_599 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_258) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_258 (ec53995_4838_1_599 p η) (ec53995_4838_1_972 p η) (ec53995_4838_1_1392 p η)

private theorem ec53995_4838_1_1402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_646 p η) (ec53995_4838_1_537 p)) (Nat.add ec53995_4838_1_819 ec53995_4838_1_827) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1293 p η (ec53995_4838_1_1246 p η)

private theorem ec53995_4838_1_1403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_408 p) (ec53995_4838_1_182 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_796 ec53995_4838_1_846) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1359 p η (ec53995_4838_1_1156 p η ec53995_4838_1_581 (ec53995_4838_1_408 p) (ec53995_4838_1_1141 p η) (ec53995_4838_1_1202 p η))

private theorem ec53995_4838_1_1404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_796 ec53995_4838_1_846) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1403 p η (ec53995_4838_1_314 p)

private theorem ec53995_4838_1_1405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) (Nat.add ec53995_4838_1_564 ec53995_4838_1_313) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1398 p (ec53995_4838_1_891 p ec53995_4838_1_276 Bool.true (nat_lit 822405) (ec53995_4838_1_895 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_73 (nat_lit 0) ec53995_4838_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4838_1_884 p)) (ec53995_4838_1_1134 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53995_4838_1_1406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_570 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_216) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_216 (ec53995_4838_1_570 p η) (ec53995_4838_1_919 p η) (ec53995_4838_1_1399 p η)

private theorem ec53995_4838_1_1407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_216 (ec53995_4838_1_919 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_216 (ec53995_4838_1_570 p η) (ec53995_4838_1_919 p η) (ec53995_4838_1_1399 p η)

private theorem ec53995_4838_1_1408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_570 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_216) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_216 (ec53995_4838_1_570 p η) (ec53995_4838_1_919 p η) (ec53995_4838_1_1399 p η)

private theorem ec53995_4838_1_1409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_451 p η) ec53995_4838_1_753 → @Eq Real (ec53995_4838_1_599 p η) (ec53995_4838_1_451 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_726 ec53995_4838_1_753) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1166 p η (ec53995_4838_1_599 p η) (ec53995_4838_1_451 p η) ec53995_4838_1_726 ec53995_4838_1_753 (ec53995_4838_1_1400 p η)

private theorem ec53995_4838_1_1410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_449 p η)) (Nat.mul (nat_lit 4) ec53995_4838_1_745) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (Nat.add (Nat.add ec53995_4838_1_1177 ec53995_4838_1_1183) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec53995_4838_1_745) ec53995_4838_1_752)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (Nat.add ec53995_4838_1_1177 ec53995_4838_1_1183) Bool.true → @LT.lt Real Real.instLT (ec53995_4838_1_398 p) (ec53995_4838_1_449 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) (Nat.add ec53995_4838_1_1177 ec53995_4838_1_1183) (ec53995_4838_1_398 p) (ec53995_4838_1_449 p η) ec53995_4838_1_752 (Nat.mul (nat_lit 4) ec53995_4838_1_745) (ec53995_4838_1_1381 p η)

private theorem ec53995_4838_1_1411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 65535)) ec53995_4838_1_958) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_958 Bool.false (nat_lit 65535) (ec53995_4838_1_1404 p η)

private theorem ec53995_4838_1_1412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_270 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_174 (ec53995_4838_1_270 p η) (ec53995_4838_1_876 p η) (ec53995_4838_1_1407 p η)

private theorem ec53995_4838_1_1413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_174 (ec53995_4838_1_876 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_174 (ec53995_4838_1_270 p η) (ec53995_4838_1_876 p η) (ec53995_4838_1_1407 p η)

private theorem ec53995_4838_1_1414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_270 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_174 (ec53995_4838_1_270 p η) (ec53995_4838_1_876 p η) (ec53995_4838_1_1407 p η)

private theorem ec53995_4838_1_1415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_599 p η) ec53995_4838_1_716 → @Eq Real (ec53995_4838_1_570 p η) (ec53995_4838_1_599 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_711 ec53995_4838_1_716) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1166 p η (ec53995_4838_1_570 p η) (ec53995_4838_1_599 p η) ec53995_4838_1_711 ec53995_4838_1_716 (ec53995_4838_1_1408 p η)

private theorem ec53995_4838_1_1416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_1046 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_960 ec53995_4838_1_1046) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_960 ec53995_4838_1_1046 Bool.false Bool.false (ec53995_4838_1_1411 p η)

private theorem ec53995_4838_1_1417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_539 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_107 (ec53995_4838_1_539 p η) (ec53995_4838_1_697 p) (ec53995_4838_1_1413 p η)

private theorem ec53995_4838_1_1418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_107 (ec53995_4838_1_697 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_107 (ec53995_4838_1_539 p η) (ec53995_4838_1_697 p) (ec53995_4838_1_1413 p η)

private theorem ec53995_4838_1_1419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_539 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_107 (ec53995_4838_1_539 p η) (ec53995_4838_1_697 p) (ec53995_4838_1_1413 p η)

private theorem ec53995_4838_1_1420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) ec53995_4838_1_119 ec53995_4838_1_657 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_270 p η) ec53995_4838_1_119) (Nat.add ec53995_4838_1_690 ec53995_4838_1_657) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1160 p η (ec53995_4838_1_270 p η) ec53995_4838_1_119 ec53995_4838_1_690 ec53995_4838_1_657 (ec53995_4838_1_1414 p η)

private theorem ec53995_4838_1_1421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_542 ec53995_4838_1_814) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_542 ec53995_4838_1_814 Bool.true Bool.true (ec53995_4838_1_1088 p η ec53995_4838_1_513 Bool.true (nat_lit 45327284197686888675016703) (ec53995_4838_1_1096 p η OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_73 (nat_lit 0) ec53995_4838_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4838_1_1083 p η)) (ec53995_4838_1_1237 p η) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53995_4838_1_1347 p η)

private theorem ec53995_4838_1_1422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4838_1_363) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_46) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_46 ec53995_4838_1_363 (ec53995_4838_1_392 p) (ec53995_4838_1_1418 p η)

private theorem ec53995_4838_1_1423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) ec53995_4838_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_46) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_46 ec53995_4838_1_363 (ec53995_4838_1_392 p) (ec53995_4838_1_1418 p η)

private theorem ec53995_4838_1_1424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_46 (ec53995_4838_1_392 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_46 ec53995_4838_1_363 (ec53995_4838_1_392 p) (ec53995_4838_1_1418 p η)

private theorem ec53995_4838_1_1425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_285 p η) ec53995_4838_1_695 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_539 p η) (ec53995_4838_1_285 p η)) (Nat.add ec53995_4838_1_683 ec53995_4838_1_695) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1160 p η (ec53995_4838_1_539 p η) (ec53995_4838_1_285 p η) ec53995_4838_1_683 ec53995_4838_1_695 (ec53995_4838_1_1417 p η)

private theorem ec53995_4838_1_1426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_570 p η) ec53995_4838_1_710 → @Eq Real (ec53995_4838_1_539 p η) (ec53995_4838_1_570 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_676 ec53995_4838_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1166 p η (ec53995_4838_1_539 p η) (ec53995_4838_1_570 p η) ec53995_4838_1_676 ec53995_4838_1_710 (ec53995_4838_1_1419 p η)

private theorem ec53995_4838_1_1427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_884 p) (Nat.add ec53995_4838_1_712 ec53995_4838_1_705) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_894 p ec53995_4838_1_712 ec53995_4838_1_705 Bool.true Bool.true (ec53995_4838_1_894 p ec53995_4838_1_332 ec53995_4838_1_541 Bool.false Bool.true (ec53995_4838_1_891 p ec53995_4838_1_305 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_884 p) ec53995_4838_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_255 (nat_lit 0) (ec53995_4838_1_885 p ec53995_4838_1_0 ec53995_4838_1_139 ec53995_4838_1_236 (ec53995_4838_1_1090 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4838_1_884 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53995_4838_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec53995_4838_1_891 p ec53995_4838_1_495 Bool.true (nat_lit 8191) (ec53995_4838_1_895 p ec53995_4838_1_389 ec53995_4838_1_138 ec53995_4838_1_329 ec53995_4838_1_273 (ec53995_4838_1_892 p ec53995_4838_1_363 ec53995_4838_1_296 (nat_lit 10) (ec53995_4838_1_885 p ec53995_4838_1_62 ec53995_4838_1_363 ec53995_4838_1_407 (ec53995_4838_1_1043 p))) (ec53995_4838_1_889 p ec53995_4838_1_73 ec53995_4838_1_235 (nat_lit 7) (ec53995_4838_1_1134 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53995_4838_1_59 ec53995_4838_1_578 (Nat.add ec53995_4838_1_220 ec53995_4838_1_184) ec53995_4838_1_389 ec53995_4838_1_138 (Nat.mul (nat_lit 10) ec53995_4838_1_171) (Nat.mul (nat_lit 7) ec53995_4838_1_104) (ec53995_4838_1_633 ec53995_4838_1_363 ec53995_4838_1_171 (nat_lit 10) (ec53995_4838_1_627 ec53995_4838_1_29 ec53995_4838_1_363 ec53995_4838_1_213 ec53995_4838_1_629)) (ec53995_4838_1_639 ec53995_4838_1_73 ec53995_4838_1_104 (nat_lit 7) (ec53995_4838_1_628 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_4838_1_925)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4838_1_631 ec53995_4838_1_384 ec53995_4838_1_127 ec53995_4838_1_220 ec53995_4838_1_184 (ec53995_4838_1_639 ec53995_4838_1_363 ec53995_4838_1_163 (nat_lit 100) (ec53995_4838_1_628 ec53995_4838_1_29 ec53995_4838_1_363 ec53995_4838_1_213 ec53995_4838_1_629)) (ec53995_4838_1_633 ec53995_4838_1_73 ec53995_4838_1_108 (nat_lit 70) (ec53995_4838_1_627 (nat_lit 1) ec53995_4838_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53995_4838_1_925)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec53995_4838_1_1405 p)

private theorem ec53995_4838_1_1428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) ec53995_4838_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 ec53995_4838_1_25) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η ec53995_4838_1_25 ec53995_4838_1_73 (ec53995_4838_1_240 p) (ec53995_4838_1_1424 p η)

private theorem ec53995_4838_1_1429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4838_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 ec53995_4838_1_25) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η ec53995_4838_1_25 ec53995_4838_1_73 (ec53995_4838_1_240 p) (ec53995_4838_1_1424 p η)

private theorem ec53995_4838_1_1430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η) ec53995_4838_1_25 (ec53995_4838_1_240 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1159 p η ec53995_4838_1_25 ec53995_4838_1_73 (ec53995_4838_1_240 p) (ec53995_4838_1_1424 p η)

private theorem ec53995_4838_1_1431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53995_4838_1_363) (Nat.mul (nat_lit 2) ec53995_4838_1_656) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1165 p η ec53995_4838_1_363 ec53995_4838_1_656 (nat_lit 2) (ec53995_4838_1_1423 p η)

private theorem ec53995_4838_1_1432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53995_4838_1_363)) (Nat.mul (nat_lit 100) ec53995_4838_1_653) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1161 p η ec53995_4838_1_363 ec53995_4838_1_653 (nat_lit 100) (ec53995_4838_1_1422 p η)

private theorem ec53995_4838_1_1433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4838_1_111 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_615 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1157 p η (nat_lit 1) (ec53995_4838_1_111 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785090135949540234364880)) (ec53995_4838_1_1430 p η)

private theorem ec53995_4838_1_1434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (ec53995_4838_1_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_615 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1156 p η (nat_lit 1) (ec53995_4838_1_111 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785090135949540234364880)) (ec53995_4838_1_1430 p η)

private theorem ec53995_4838_1_1435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53995_4838_1_73)) (Nat.mul (nat_lit 18446744073709551616) ec53995_4838_1_637) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1161 p η ec53995_4838_1_73 ec53995_4838_1_637 (nat_lit 18446744073709551616) (ec53995_4838_1_1429 p η)

private theorem ec53995_4838_1_1436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53995_4838_1_73) (Nat.mul (nat_lit 70) ec53995_4838_1_640) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1170 p η (nat_lit 70) (ec53995_4838_1_1428 p η)

private theorem ec53995_4838_1_1437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53995_4838_1_73) (Nat.mul (nat_lit 1048576) ec53995_4838_1_640) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1170 p η (nat_lit 1048576) (ec53995_4838_1_1428 p η)

private theorem ec53995_4838_1_1438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_431 p) (ec53995_4838_1_373 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_810 ec53995_4838_1_798) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1312 p η (ec53995_4838_1_1316 p η)

private theorem ec53995_4838_1_1439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_810 ec53995_4838_1_798) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1438 p η (ec53995_4838_1_402 p)

private theorem ec53995_4838_1_1440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) ec53995_4838_1_127 ec53995_4838_1_654 → @LT.lt Real Real.instLT ec53995_4838_1_384 ec53995_4838_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_678 ec53995_4838_1_654) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1167 p η ec53995_4838_1_384 ec53995_4838_1_127 ec53995_4838_1_678 ec53995_4838_1_654 (ec53995_4838_1_1432 p η)

private theorem ec53995_4838_1_1441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4838_1_519 (ec53995_4838_1_408 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3856920) ec53995_4838_1_155 (ec53995_4838_1_863 p) (Nat.add ec53995_4838_1_712 ec53995_4838_1_705) ec53995_4838_1_519 (ec53995_4838_1_408 p) (Nat.add ec53995_4838_1_259 ec53995_4838_1_328) (ec53995_4838_1_190 ec53995_4838_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4838_1_884 p) ec53995_4838_1_139 ec53995_4838_1_388 ec53995_4838_1_259 ec53995_4838_1_328 (ec53995_4838_1_883 p ec53995_4838_1_0 ec53995_4838_1_139 ec53995_4838_1_236 (ec53995_4838_1_1090 p)) (ec53995_4838_1_889 p ec53995_4838_1_363 ec53995_4838_1_291 (nat_lit 64) (ec53995_4838_1_883 p ec53995_4838_1_62 ec53995_4838_1_363 ec53995_4838_1_407 (ec53995_4838_1_1043 p)))) (ec53995_4838_1_885 p ec53995_4838_1_102 (ec53995_4838_1_408 p) ec53995_4838_1_702 (ec53995_4838_1_886 p)) (nat_lit 1279) ((by decide +kernel)) (ec53995_4838_1_1427 p)

private theorem ec53995_4838_1_1442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (ec53995_4838_1_298 p η) (ec53995_4838_1_209 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_832 ec53995_4838_1_957) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1168 p η (ec53995_4838_1_298 p η) (ec53995_4838_1_209 p η) ec53995_4838_1_832 ec53995_4838_1_957 (ec53995_4838_1_1157 p η ec53995_4838_1_536 (ec53995_4838_1_298 p η) (ec53995_4838_1_1137 p η) (ec53995_4838_1_1233 p η)) (ec53995_4838_1_1378 p η)

private theorem ec53995_4838_1_1443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add (nat_lit 0) ec53995_4838_1_640) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1167 p η OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4838_1_73 (nat_lit 0) ec53995_4838_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4838_1_1158 p η)) (ec53995_4838_1_1428 p η)

private theorem ec53995_4838_1_1444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add (nat_lit 0) ec53995_4838_1_640) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1443 p η OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53995_4838_1_1445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_897 ec53995_4838_1_993) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1270 p (ec53995_4838_1_1363 p)

private theorem ec53995_4838_1_1446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_373 p) ec53995_4838_1_812 → @LT.lt Real Real.instLT ec53995_4838_1_128 (ec53995_4838_1_373 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_660 ec53995_4838_1_812) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1167 p η ec53995_4838_1_128 (ec53995_4838_1_373 p) ec53995_4838_1_660 ec53995_4838_1_812 (ec53995_4838_1_1435 p η)

private theorem ec53995_4838_1_1447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53995_4838_1_947) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_947 Bool.false (nat_lit 3276799) (ec53995_4838_1_1439 p η)

private theorem ec53995_4838_1_1448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4838_1_373 p) ec53995_4838_1_128 → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4838_1_373 p) ec53995_4838_1_128) (ec53995_4838_1_408 p) ec53995_4838_1_519 (ec53995_4838_1_50 (nat_lit 64) (ec53995_4838_1_373 p) ec53995_4838_1_73 (ec53995_4838_1_1151 p)) (ec53995_4838_1_1441 p)

private theorem ec53995_4838_1_1449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec53995_4838_1_128 (ec53995_4838_1_373 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_4838_1_373 p) ec53995_4838_1_128 (ec53995_4838_1_1448 p)

private theorem ec53995_4838_1_1450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_832 ec53995_4838_1_957) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1442 p η (ec53995_4838_1_1150 p η)

private theorem ec53995_4838_1_1451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add ec53995_4838_1_845 ec53995_4838_1_749) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1377 p η (ec53995_4838_1_1264 p η)

private theorem ec53995_4838_1_1452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 60446272533987384967692287)) ec53995_4838_1_662) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_662 Bool.true (nat_lit 60446272533987384967692287) (ec53995_4838_1_1444 p η)

private theorem ec53995_4838_1_1453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) ec53995_4838_1_1128 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1017 p) (Nat.add ec53995_4838_1_1051 ec53995_4838_1_1128) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1021 p ec53995_4838_1_1051 ec53995_4838_1_1128 Bool.true Bool.false (ec53995_4838_1_1445 p)

private theorem ec53995_4838_1_1454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_1001 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_952 ec53995_4838_1_1001) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_952 ec53995_4838_1_1001 Bool.false Bool.false (ec53995_4838_1_1447 p η)

private theorem ec53995_4838_1_1455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53995_4838_1_1005) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_1005 Bool.false (nat_lit 3276799) (ec53995_4838_1_1450 p η)

private theorem ec53995_4838_1_1456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT (ec53995_4838_1_567 p) (ec53995_4838_1_398 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_834 ec53995_4838_1_752) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1284 p η (ec53995_4838_1_1381 p η)

private theorem ec53995_4838_1_1457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_4 η) (ec53995_4838_1_111 p))) (Nat.add ec53995_4838_1_852 ec53995_4838_1_625) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4838_1_1158 p η) (ec53995_4838_1_4 η) (ec53995_4838_1_111 p) ec53995_4838_1_852 ec53995_4838_1_625 (ec53995_4838_1_1157 p η ec53995_4838_1_598 (ec53995_4838_1_4 η) (ec53995_4838_1_1149 p η) (ec53995_4838_1_1155 p η)) (ec53995_4838_1_1433 p η)

private theorem ec53995_4838_1_1458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_992 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_1010 ec53995_4838_1_992) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_1010 ec53995_4838_1_992 Bool.false Bool.false (ec53995_4838_1_1455 p η)

private theorem ec53995_4838_1_1459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_939 ec53995_4838_1_822) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1357 p η (ec53995_4838_1_1330 p η)

private theorem ec53995_4838_1_1460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (ec53995_4838_1_289 p η) ec53995_4838_1_778 → @Eq Real (ec53995_4838_1_289 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_4 η) (ec53995_4838_1_111 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_928 ec53995_4838_1_778) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1163 p η (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_4 η) (ec53995_4838_1_111 p)) (ec53995_4838_1_289 p η) ec53995_4838_1_928 ec53995_4838_1_778 (ec53995_4838_1_1457 p η)

private theorem ec53995_4838_1_1461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add ec53995_4838_1_858 ec53995_4838_1_835) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1329 p η (ec53995_4838_1_1368 p η)

private theorem ec53995_4838_1_1462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_458 p η) ec53995_4838_1_391) (Nat.add ec53995_4838_1_843 ec53995_4838_1_679) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1160 p η (ec53995_4838_1_458 p η) ec53995_4838_1_391 ec53995_4838_1_843 ec53995_4838_1_679 (ec53995_4838_1_1156 p η ec53995_4838_1_551 (ec53995_4838_1_458 p η) (ec53995_4838_1_1138 p η) (ec53995_4838_1_1220 p η)) (ec53995_4838_1_1431 p η)

private theorem ec53995_4838_1_1463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_839 ec53995_4838_1_980) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1314 p η (ec53995_4838_1_1395 p η)

private theorem ec53995_4838_1_1464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_949 ec53995_4838_1_1003) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1344 p (ec53995_4838_1_1385 p)

private theorem ec53995_4838_1_1465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_445 ec53995_4838_1_575) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1059 p ec53995_4838_1_128 (ec53995_4838_1_373 p) ec53995_4838_1_445 ec53995_4838_1_575 (ec53995_4838_1_1063 p ec53995_4838_1_73 ec53995_4838_1_416 (nat_lit 18446744073709551616) (ec53995_4838_1_1054 p ec53995_4838_1_9 ec53995_4838_1_73 (ec53995_4838_1_242 p) (ec53995_4838_1_1212 p))) (ec53995_4838_1_1187 p) (ec53995_4838_1_1449 p)

private theorem ec53995_4838_1_1466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_887 ec53995_4838_1_906) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) (hη' : @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402))))) ↦ ec53995_4838_1_1261 p η hη hη' (ec53995_4838_1_1421 p η)

private theorem ec53995_4838_1_1467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.mul (Nat.succ (nat_lit 613774)) ec53995_4838_1_791) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1062 p ec53995_4838_1_791 Bool.true (nat_lit 613774) (ec53995_4838_1_1465 p)

private theorem ec53995_4838_1_1468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) ec53995_4838_1_913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_807 ec53995_4838_1_913) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1065 p ec53995_4838_1_807 ec53995_4838_1_913 Bool.true Bool.false (ec53995_4838_1_1467 p)

private theorem ec53995_4838_1_1469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) ec53995_4838_1_1080 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1058 p) (Nat.add ec53995_4838_1_1075 ec53995_4838_1_1080) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4838_1_1065 p ec53995_4838_1_1075 ec53995_4838_1_1080 Bool.true Bool.true (ec53995_4838_1_1464 p)

private theorem ec53995_4838_1_1470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_1036 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_996 ec53995_4838_1_1036) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) (hη' : @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402))))) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_996 ec53995_4838_1_1036 Bool.true Bool.false (ec53995_4838_1_1466 p η hη hη')

private theorem ec53995_4838_1_1471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_298 p η) (ec53995_4838_1_111 p)) (Nat.add ec53995_4838_1_836 ec53995_4838_1_621) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1160 p η (ec53995_4838_1_298 p η) (ec53995_4838_1_111 p) ec53995_4838_1_836 ec53995_4838_1_621 (ec53995_4838_1_1156 p η ec53995_4838_1_536 (ec53995_4838_1_298 p η) (ec53995_4838_1_1137 p η) (ec53995_4838_1_1233 p η)) (ec53995_4838_1_1434 p η)

private theorem ec53995_4838_1_1472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT (ec53995_4838_1_398 p) (ec53995_4838_1_867 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_755 ec53995_4838_1_761) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1389 p η (ec53995_4838_1_1364 p η)

private theorem ec53995_4838_1_1473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_867 p η) (ec53995_4838_1_851 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_760 ec53995_4838_1_955) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1383 p η (ec53995_4838_1_1402 p η)

private theorem ec53995_4838_1_1474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_760 ec53995_4838_1_955) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1473 p η (ec53995_4838_1_855 p η)

private theorem ec53995_4838_1_1475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_500 ec53995_4838_1_638) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1297 p η (ec53995_4838_1_1449 p)

private theorem ec53995_4838_1_1476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_373 p) ec53995_4838_1_119) (Nat.add ec53995_4838_1_812 ec53995_4838_1_657) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1311 p η (ec53995_4838_1_1437 p η)

private theorem ec53995_4838_1_1477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT ec53995_4838_1_128 (ec53995_4838_1_373 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_660 ec53995_4838_1_812) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1446 p η (ec53995_4838_1_1301 p η)

private theorem ec53995_4838_1_1478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_881 ec53995_4838_1_998) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1247 p η (ec53995_4838_1_1459 p η)

private theorem ec53995_4838_1_1479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.mul (Nat.succ (nat_lit 2457196)) ec53995_4838_1_842) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1088 p η ec53995_4838_1_842 Bool.true (nat_lit 2457196) (ec53995_4838_1_1475 p η)

private theorem ec53995_4838_1_1480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_956 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_850 ec53995_4838_1_956) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_850 ec53995_4838_1_956 Bool.true Bool.false (ec53995_4838_1_1479 p η)

private theorem ec53995_4838_1_1481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_4838_1_999) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_999 Bool.false (nat_lit 49) (ec53995_4838_1_1474 p η)

private theorem ec53995_4838_1_1482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_1127 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_1053 ec53995_4838_1_1127) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_1053 ec53995_4838_1_1127 Bool.true Bool.true (ec53995_4838_1_1478 p η)

private theorem ec53995_4838_1_1483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (ec53995_4838_1_458 p η) (ec53995_4838_1_399 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_844 ec53995_4838_1_920) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1168 p η (ec53995_4838_1_458 p η) (ec53995_4838_1_399 p η) ec53995_4838_1_844 ec53995_4838_1_920 (ec53995_4838_1_1157 p η ec53995_4838_1_551 (ec53995_4838_1_458 p η) (ec53995_4838_1_1138 p η) (ec53995_4838_1_1220 p η)) (ec53995_4838_1_1471 p η)

private theorem ec53995_4838_1_1484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_599 p η) (ec53995_4838_1_451 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_726 ec53995_4838_1_753) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1409 p η (ec53995_4838_1_1397 p η)

private theorem ec53995_4838_1_1485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (Nat.add (Nat.add ec53995_4838_1_1177 ec53995_4838_1_1183) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec53995_4838_1_745) ec53995_4838_1_752)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (Nat.add ec53995_4838_1_1177 ec53995_4838_1_1183) Bool.true → @LT.lt Real Real.instLT (ec53995_4838_1_398 p) (ec53995_4838_1_449 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1410 p η (ec53995_4838_1_1396 p η)

private theorem ec53995_4838_1_1486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (Nat.add (Nat.add ec53995_4838_1_1177 ec53995_4838_1_1183) (Nat.mul (Nat.succ (nat_lit 24)) (Nat.add (Nat.mul (nat_lit 4) ec53995_4838_1_745) ec53995_4838_1_752)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (Nat.add ec53995_4838_1_1177 ec53995_4838_1_1183) Bool.true → @LT.lt Real Real.instLT (ec53995_4838_1_398 p) (ec53995_4838_1_449 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1485 p η (nat_lit 24)

private theorem ec53995_4838_1_1487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785090135949540234364880) ec53995_4838_1_615 (ec53995_4838_1_1152 p η)) (Nat.add ec53995_4838_1_1177 ec53995_4838_1_1183) Bool.true → @LT.lt Real Real.instLT (ec53995_4838_1_398 p) (ec53995_4838_1_449 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1486 p η ((by decide +kernel))

private theorem ec53995_4838_1_1488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_726 ec53995_4838_1_753) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1484 p η (ec53995_4838_1_1042 p η)

private theorem ec53995_4838_1_1489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_844 ec53995_4838_1_920) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1483 p η (ec53995_4838_1_1173 p η)

private theorem ec53995_4838_1_1490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_570 p η) (ec53995_4838_1_599 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_711 ec53995_4838_1_716) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1415 p η (ec53995_4838_1_1401 p η)

private theorem ec53995_4838_1_1491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_4838_1_914) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_914 Bool.false (nat_lit 49) (ec53995_4838_1_1488 p η)

private theorem ec53995_4838_1_1492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53995_4838_1_989) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_989 Bool.false (nat_lit 3276799) (ec53995_4838_1_1489 p η)

private theorem ec53995_4838_1_1493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_711 ec53995_4838_1_716) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1490 p η (ec53995_4838_1_1178 p η)

private theorem ec53995_4838_1_1494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_4838_1_910) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_910 Bool.false (nat_lit 49) (ec53995_4838_1_1493 p η)

private theorem ec53995_4838_1_1495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT (ec53995_4838_1_439 p) (ec53995_4838_1_515 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_853 ec53995_4838_1_917) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1167 p η (ec53995_4838_1_439 p) (ec53995_4838_1_515 p) ec53995_4838_1_853 ec53995_4838_1_917 (ec53995_4838_1_1161 p η (ec53995_4838_1_408 p) ec53995_4838_1_847 (nat_lit 65536) (ec53995_4838_1_1157 p η ec53995_4838_1_581 (ec53995_4838_1_408 p) (ec53995_4838_1_1141 p η) (ec53995_4838_1_1202 p η))) (ec53995_4838_1_1476 p η)

private theorem ec53995_4838_1_1496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_853 ec53995_4838_1_917) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1495 p η (ec53995_4838_1_589 p)

private theorem ec53995_4838_1_1497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_539 p η) (ec53995_4838_1_570 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_676 ec53995_4838_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1426 p η (ec53995_4838_1_1406 p η)

private theorem ec53995_4838_1_1498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_676 ec53995_4838_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1497 p η (ec53995_4838_1_1004 p η)

private theorem ec53995_4838_1_1499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_918 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_912 ec53995_4838_1_918) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_912 ec53995_4838_1_918 Bool.false Bool.false (ec53995_4838_1_1494 p η)

private theorem ec53995_4838_1_1500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_685 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_991 ec53995_4838_1_685) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_991 ec53995_4838_1_685 Bool.true Bool.true (ec53995_4838_1_1496 p η)

private theorem ec53995_4838_1_1501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (ec53995_4838_1_431 p) (ec53995_4838_1_689 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_800 ec53995_4838_1_929) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1335 p η (ec53995_4838_1_1462 p η)

private theorem ec53995_4838_1_1502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_289 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_4 η) (ec53995_4838_1_111 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_928 ec53995_4838_1_778) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1460 p η (ec53995_4838_1_1352 p η)

private theorem ec53995_4838_1_1503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_539 p η) (ec53995_4838_1_285 p η)) (Nat.add ec53995_4838_1_683 ec53995_4838_1_695) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1425 p η (ec53995_4838_1_1412 p η)

private theorem ec53995_4838_1_1504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_4838_1_905) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_905 Bool.false (nat_lit 49) (ec53995_4838_1_1498 p η)

private theorem ec53995_4838_1_1505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1158 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_270 p η) ec53995_4838_1_119) (Nat.add ec53995_4838_1_690 ec53995_4838_1_657) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1420 p η (ec53995_4838_1_1437 p η)

private theorem ec53995_4838_1_1506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_850 ec53995_4838_1_956) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1480 p η (ec53995_4838_1_1283 p η)

private theorem ec53995_4838_1_1507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_1041 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_1011 ec53995_4838_1_1041) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_1011 ec53995_4838_1_1041 Bool.true Bool.true (ec53995_4838_1_1506 p η)

private theorem ec53995_4838_1_1508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT ec53995_4838_1_384 ec53995_4838_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_678 ec53995_4838_1_654) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1440 p η (ec53995_4838_1_1436 p η)

private theorem ec53995_4838_1_1509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_678 ec53995_4838_1_654) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1508 p η OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53995_4838_1_1510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 65535)) ec53995_4838_1_893) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_893 Bool.true (nat_lit 65535) (ec53995_4838_1_1509 p η)

private theorem ec53995_4838_1_1511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_927 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_901 ec53995_4838_1_927) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_901 ec53995_4838_1_927 Bool.true Bool.true (ec53995_4838_1_1510 p η)

private theorem ec53995_4838_1_1512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (ec53995_4838_1_646 p η) (ec53995_4838_1_680 p η) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_818 ec53995_4838_1_902) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1294 p η (ec53995_4838_1_1503 p η)

private theorem ec53995_4838_1_1513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_818 ec53995_4838_1_902) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1512 p η (ec53995_4838_1_1176 p η)

private theorem ec53995_4838_1_1514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_4838_1_976) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_976 Bool.false (nat_lit 49) (ec53995_4838_1_1513 p η)

private theorem ec53995_4838_1_1515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_907 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_978 ec53995_4838_1_907) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_978 ec53995_4838_1_907 Bool.false Bool.false (ec53995_4838_1_1514 p η)

private theorem ec53995_4838_1_1516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_660 ec53995_4838_1_812) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1477 p η (ec53995_4838_1_1449 p)

private theorem ec53995_4838_1_1517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 3276798)) ec53995_4838_1_915) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_915 Bool.true (nat_lit 3276798) (ec53995_4838_1_1516 p η)

private theorem ec53995_4838_1_1518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53995_4838_1_289 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_270 p η) ec53995_4838_1_119) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_790 ec53995_4838_1_899) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1376 p η (ec53995_4838_1_1505 p η)

private theorem ec53995_4838_1_1519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_790 ec53995_4838_1_899) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) ↦ ec53995_4838_1_1518 p η ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53995_4838_1_270 p η)).2.1 (ec53995_4838_1_302 p η hη))

private theorem ec53995_4838_1_1520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_996 ec53995_4838_1_1036) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) (hη' : @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402))))) ↦ ec53995_4838_1_1470 p η hη hη' (ec53995_4838_1_1463 p η)

private theorem ec53995_4838_1_1521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_952 ec53995_4838_1_1001) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1454 p η (ec53995_4838_1_1481 p η)

private theorem ec53995_4838_1_1522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ (nat_lit 49)) ec53995_4838_1_970) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) ↦ ec53995_4838_1_1164 p η ec53995_4838_1_970 Bool.true (nat_lit 49) (ec53995_4838_1_1519 p η hη)

private theorem ec53995_4838_1_1523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) ec53995_4838_1_1140 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1083 p η) (Nat.add ec53995_4838_1_1103 ec53995_4838_1_1140) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) (hη' : @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402))))) ↦ ec53995_4838_1_1092 p η ec53995_4838_1_1103 ec53995_4838_1_1140 Bool.true Bool.true (ec53995_4838_1_1520 p η hη hη')

private theorem ec53995_4838_1_1524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_921 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_973 ec53995_4838_1_921) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_973 ec53995_4838_1_921 Bool.true Bool.true (ec53995_4838_1_1522 p η hη)

private theorem ec53995_4838_1_1525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_1098 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_1074 ec53995_4838_1_1098) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_1074 ec53995_4838_1_1098 Bool.false Bool.false (ec53995_4838_1_1521 p η)

private theorem ec53995_4838_1_1526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_1010 ec53995_4838_1_992) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1458 p η (ec53995_4838_1_1492 p η)

private theorem ec53995_4838_1_1527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_991 ec53995_4838_1_685) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1500 p η (ec53995_4838_1_1452 p η)

private theorem ec53995_4838_1_1528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_1130 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_1097 ec53995_4838_1_1130) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_1097 ec53995_4838_1_1130 Bool.false Bool.true (ec53995_4838_1_1526 p η)

private theorem ec53995_4838_1_1529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_1007 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_1030 ec53995_4838_1_1007) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_1030 ec53995_4838_1_1007 Bool.true Bool.true (ec53995_4838_1_1527 p η)

private theorem ec53995_4838_1_1530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_912 ec53995_4838_1_918) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1499 p η (ec53995_4838_1_1491 p η)

private theorem ec53995_4838_1_1531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_1048 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_1013 ec53995_4838_1_1048) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_1013 ec53995_4838_1_1048 Bool.false Bool.true (ec53995_4838_1_1530 p η)

private theorem ec53995_4838_1_1532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_978 ec53995_4838_1_907) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1515 p η (ec53995_4838_1_1504 p η)

private theorem ec53995_4838_1_1533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_960 ec53995_4838_1_1046) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1416 p η (ec53995_4838_1_1532 p η)

private theorem ec53995_4838_1_1534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_973 ec53995_4838_1_921) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) ↦ ec53995_4838_1_1524 p η hη (ec53995_4838_1_1517 p η)

private theorem ec53995_4838_1_1535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4838_1_398 p) (ec53995_4838_1_567 p) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4838_1_398 p) (ec53995_4838_1_567 p)) ↦ ec53995_4838_1_1169 p (ec53995_4838_1_1453 p (ec53995_4838_1_1384 p (ec53995_4838_1_1211 p (ec53995_4838_1_1227 p (ec53995_4838_1_1070 p (ec53995_4838_1_1239 p (ec53995_4838_1_1153 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 45288601375364320854026000) ec53995_4838_1_360 (ec53995_4838_1_1045 p) (Nat.add ec53995_4838_1_1075 ec53995_4838_1_1080) (ec53995_4838_1_373 p) (ec53995_4838_1_103 p) ec53995_4838_1_575 (Nat.mul (nat_lit 4) ec53995_4838_1_592) (ec53995_4838_1_1187 p) (ec53995_4838_1_1063 p (ec53995_4838_1_39 p) ec53995_4838_1_592 (nat_lit 4) (ec53995_4838_1_1054 p ec53995_4838_1_320 (ec53995_4838_1_39 p) (ec53995_4838_1_997 p) (ec53995_4838_1_1145 p))) (nat_lit 205424) ((by decide +kernel)) Bool.true (ec53995_4838_1_1469 p (ec53995_4838_1_1362 p (ec53995_4838_1_1300 p (ec53995_4838_1_1468 p (ec53995_4838_1_1062 p ec53995_4838_1_911 Bool.false (nat_lit 819199) (ec53995_4838_1_1060 p (ec53995_4838_1_431 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4838_1_565 p) ec53995_4838_1_397) ec53995_4838_1_549 ec53995_4838_1_833 (ec53995_4838_1_1054 p ec53995_4838_1_248 (ec53995_4838_1_431 p) (ec53995_4838_1_924 p) (ec53995_4838_1_1186 p)) (ec53995_4838_1_1066 p (ec53995_4838_1_565 p) ec53995_4838_1_397 ec53995_4838_1_609 ec53995_4838_1_524 (ec53995_4838_1_1056 p ec53995_4838_1_345 (ec53995_4838_1_565 p) (ec53995_4838_1_1009 p) (ec53995_4838_1_1057 p)) (ec53995_4838_1_1064 p ec53995_4838_1_363 ec53995_4838_1_517 (nat_lit 1) (ec53995_4838_1_1056 p ec53995_4838_1_176 ec53995_4838_1_363 (ec53995_4838_1_821 p) (ec53995_4838_1_1199 p)))) (ec53995_4838_1_50 (nat_lit 1) (ec53995_4838_1_398 p) (ec53995_4838_1_537 p) (ec53995_4838_1_401 p) h))))))))))))))) ((by decide +kernel))

private theorem ec53995_4838_1_1536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), (@LT.lt Real Real.instLT (ec53995_4838_1_567 p) (ec53995_4838_1_398 p) → False) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec53995_4838_1_398 p) (ec53995_4838_1_567 p) (ec53995_4838_1_1535 p)

private theorem ec53995_4838_1_1537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_1074 ec53995_4838_1_1098) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1525 p η (ec53995_4838_1_1533 p η)

private theorem ec53995_4838_1_1538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_1013 ec53995_4838_1_1048) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) ↦ ec53995_4838_1_1531 p η (ec53995_4838_1_1534 p η hη)

private theorem ec53995_4838_1_1539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) ec53995_4838_1_1154 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add ec53995_4838_1_1129 ec53995_4838_1_1154) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) ↦ ec53995_4838_1_1162 p η ec53995_4838_1_1129 ec53995_4838_1_1154 Bool.true Bool.true (ec53995_4838_1_1538 p η hη)

private theorem ec53995_4838_1_1540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1117 p η

private theorem ec53995_4838_1_1541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1119 p η

private theorem ec53995_4838_1_1542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)) (ec53995_4838_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_335 ec53995_4838_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1189 p η

private theorem ec53995_4838_1_1543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) ec53995_4838_1_92 (ec53995_4838_1_706 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_765 p η

private theorem ec53995_4838_1_1550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) ec53995_4838_1_12 (ec53995_4838_1_333 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1037 p η

private theorem ec53995_4838_1_1551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_92 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_769 p η

private theorem ec53995_4838_1_1553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1162 p η

private theorem ec53995_4838_1_1554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_768 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_771 p η

private theorem ec53995_4838_1_1556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_286 η) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) ec53995_4838_1_73)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_286 η)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_719 p η

private theorem ec53995_4838_1_1558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1122 p η

private theorem ec53995_4838_1_1559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1114 p η

private theorem ec53995_4838_1_1560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_768 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_768 p η) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_780 p η

private theorem ec53995_4838_1_1562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_346 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1108 p η

private theorem ec53995_4838_1_1563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_346 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1105 p η

private theorem ec53995_4838_1_1564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_774 p η

private theorem ec53995_4838_1_1565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1164 p η

private theorem ec53995_4838_1_1566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1120 p η

private theorem ec53995_4838_1_1567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) ec53995_4838_1_73) (ec53995_4838_1_286 η)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_286 η)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_717 p η

private theorem ec53995_4838_1_1569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_92 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_767 p η

private theorem ec53995_4838_1_1575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_335 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1110 p η

private theorem ec53995_4838_1_1576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) ec53995_4838_1_41 (ec53995_4838_1_405 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_977 p η

private theorem ec53995_4838_1_1577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_335 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1107 p η

private theorem ec53995_4838_1_1579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1118 p η

private theorem ec53995_4838_1_1580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_321 (ec53995_4838_1_1072 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1179 p η

private theorem ec53995_4838_1_1581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) η) (ec53995_4838_1_436 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_932 p η

private theorem ec53995_4838_1_1582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), Not (@LE.le Real Real.instLE (ec53995_4838_1_867 p η) (ec53995_4838_1_398 p)) → @LT.lt Real Real.instLT (ec53995_4838_1_398 p) (ec53995_4838_1_1568 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (h : Not (@LE.le Real Real.instLE (ec53995_4838_1_867 p η) (ec53995_4838_1_398 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53995_4838_1_1568 p η) (ec53995_4838_1_398 p) h

private theorem ec53995_4838_1_1583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1559 p η

private theorem ec53995_4838_1_1584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1540 p η

private theorem ec53995_4838_1_1586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1109 p η) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1109 p η) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1558 p η

private theorem ec53995_4838_1_1587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) ec53995_4838_1_41 (ec53995_4838_1_405 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1576 p η

private theorem ec53995_4838_1_1588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_346 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1562 p η

private theorem ec53995_4838_1_1591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1565 p η

private theorem ec53995_4838_1_1593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_92 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1569 p η

private theorem ec53995_4838_1_1594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1158 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1553 p η

private theorem ec53995_4838_1_1596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_346 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1563 p η

private theorem ec53995_4838_1_1597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_768 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1554 p η

private theorem ec53995_4838_1_1598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) ec53995_4838_1_92 (ec53995_4838_1_706 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1543 p η

private theorem ec53995_4838_1_1599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_286 η) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) ec53995_4838_1_73)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_286 η)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1556 p η

private theorem ec53995_4838_1_1601 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1566 p η

private theorem ec53995_4838_1_1603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_39 p) η) (ec53995_4838_1_436 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1581 p η

private theorem ec53995_4838_1_1607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_768 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_768 p η) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1560 p η

private theorem ec53995_4838_1_1608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) ec53995_4838_1_73) (ec53995_4838_1_286 η)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4838_1_58 p) (ec53995_4838_1_286 η)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1567 p η

private theorem ec53995_4838_1_1609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1579 p η

private theorem ec53995_4838_1_1614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4838_1_1111 p η) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_1111 p η) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1541 p η

private theorem ec53995_4838_1_1615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec53995_4838_1_346 (ec53995_4838_1_1100 p η) ec53995_4838_1_321 (ec53995_4838_1_1072 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1580 p η

private theorem ec53995_4838_1_1616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_92 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1551 p η

private theorem ec53995_4838_1_1618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_335 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1577 p η

private theorem ec53995_4838_1_1619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4838_1_768 p η) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1564 p η

private theorem ec53995_4838_1_1622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) ec53995_4838_1_12 (ec53995_4838_1_333 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1550 p η

private theorem ec53995_4838_1_1623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)) (ec53995_4838_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4838_1_335 ec53995_4838_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1542 p η

private theorem ec53995_4838_1_1624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4838_1_335 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) ↦ ec53995_4838_1_1575 p η

private theorem ec53995_4838_1_1625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), Not (@LE.le Real Real.instLE (ec53995_4838_1_867 p η) (ec53995_4838_1_398 p)) → @LT.lt Real Real.instLT (ec53995_4838_1_398 p) (ec53995_4838_1_1568 p η) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (h : Not (@LE.le Real Real.instLE (ec53995_4838_1_867 p η) (ec53995_4838_1_398 p))) ↦ ec53995_4838_1_1582 p η h

private theorem ec53995_4838_1_1626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η → @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402)))) → Not (@LE.le Real Real.instLE (ec53995_4838_1_867 p η) (ec53995_4838_1_398 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (η : Real) (hη : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) η) (hη' : @LE.le Real Real.instLE η (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402))))) (h : Not (@LE.le Real Real.instLE (ec53995_4838_1_867 p η) (ec53995_4838_1_398 p))) ↦ ec53995_4838_1_1536 p fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53995_4838_1_567 p) (ec53995_4838_1_398 p)) ↦ ec53995_4838_1_1169 p (ec53995_4838_1_1453 p (ec53995_4838_1_1384 p (ec53995_4838_1_1211 p (ec53995_4838_1_1227 p (ec53995_4838_1_1070 p (ec53995_4838_1_1239 p (ec53995_4838_1_1153 p (ec53995_4838_1_1292 p η (ec53995_4838_1_1523 p η hη hη' (ec53995_4838_1_1482 p η (ec53995_4838_1_1507 p η (ec53995_4838_1_1340 p η (ec53995_4838_1_1088 p η ec53995_4838_1_937 Bool.true (nat_lit 3276799) (ec53995_4838_1_1325 p η (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 2) (ec53995_4838_1_398 p) (ec53995_4838_1_1617 p η) (ec53995_4838_1_401 p) (ec53995_4838_1_1487 p η (ec53995_4838_1_1594 p η ec53995_4838_1_1177 ec53995_4838_1_1183 Bool.true Bool.true (ec53995_4838_1_1594 p η ec53995_4838_1_1125 ec53995_4838_1_1139 Bool.true Bool.false (ec53995_4838_1_1529 p η (ec53995_4838_1_1511 p η (ec53995_4838_1_1591 p η ec53995_4838_1_922 Bool.true (nat_lit 49) (ec53995_4838_1_1472 p η (ec53995_4838_1_1625 p η h))))) (ec53995_4838_1_1537 p η)) (ec53995_4838_1_1539 p η hη (ec53995_4838_1_1528 p η (ec53995_4838_1_1594 p η ec53995_4838_1_950 ec53995_4838_1_1079 Bool.true Bool.false (ec53995_4838_1_1591 p η ec53995_4838_1_943 Bool.true (nat_lit 24) (ec53995_4838_1_1456 p η h_1)) (ec53995_4838_1_1594 p η ec53995_4838_1_990 ec53995_4838_1_986 Bool.false Bool.false (ec53995_4838_1_1591 p η ec53995_4838_1_988 Bool.false (nat_lit 3276799) (ec53995_4838_1_1501 p η (ec53995_4838_1_68 (ec53995_4838_1_398 p) (ec53995_4838_1_1617 p η) (ec53995_4838_1_401 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 80) ec53995_4838_1_335 (ec53995_4838_1_1099 p η) (Nat.add ec53995_4838_1_1052 ec53995_4838_1_1012) (ec53995_4838_1_398 p) (ec53995_4838_1_449 p η) ec53995_4838_1_563 (Nat.mul (nat_lit 4) ec53995_4838_1_525) (ec53995_4838_1_1623 p η) (ec53995_4838_1_1584 p η (ec53995_4838_1_1617 p η) ec53995_4838_1_525 (nat_lit 4) (ec53995_4838_1_1624 p η ec53995_4838_1_261 (ec53995_4838_1_1617 p η) (ec53995_4838_1_1034 p η) (ec53995_4838_1_1190 p η))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec53995_4838_1_1609 p η ec53995_4838_1_1052 ec53995_4838_1_1012 Bool.true Bool.true (ec53995_4838_1_1609 p η ec53995_4838_1_968 ec53995_4838_1_948 Bool.true Bool.false (ec53995_4838_1_1609 p η ec53995_4838_1_838 ec53995_4838_1_865 Bool.true Bool.false (ec53995_4838_1_1601 p η ec53995_4838_1_828 Bool.true (nat_lit 1) (ec53995_4838_1_1614 p η (ec53995_4838_1_398 p) (ec53995_4838_1_1585 p η) ec53995_4838_1_556 ec53995_4838_1_582 (ec53995_4838_1_1624 p η ec53995_4838_1_307 (ec53995_4838_1_398 p) (ec53995_4838_1_1050 p η) (ec53995_4838_1_1180 p η)) (ec53995_4838_1_1618 p η ec53995_4838_1_324 (ec53995_4838_1_1585 p η) (ec53995_4838_1_1071 p η) (ec53995_4838_1_1106 p η)) (ec53995_4838_1_1625 p η h))) (ec53995_4838_1_1327 p η)) (ec53995_4838_1_1451 p η)) (ec53995_4838_1_1374 p η (ec53995_4838_1_1609 p η ec53995_4838_1_521 ec53995_4838_1_758 Bool.false Bool.true (ec53995_4838_1_1601 p η ec53995_4838_1_476 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4838_1_1589 p η) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_1602 p η) (nat_lit 0) ec53995_4838_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4838_1_1589 p η)) (ec53995_4838_1_1618 p η ec53995_4838_1_109 (ec53995_4838_1_1602 p η) (ec53995_4838_1_936 p η) (ec53995_4838_1_1215 p η)) (ec53995_4838_1_302 p η hη))) (ec53995_4838_1_1614 p η (ec53995_4838_1_567 p) (ec53995_4838_1_398 p) ec53995_4838_1_432 ec53995_4838_1_563 (ec53995_4838_1_1584 p η (ec53995_4838_1_537 p) ec53995_4838_1_378 (nat_lit 2) (ec53995_4838_1_1624 p η ec53995_4838_1_30 (ec53995_4838_1_537 p) (ec53995_4838_1_688 p η) (ec53995_4838_1_1226 p η))) (ec53995_4838_1_1623 p η) h_1)))))))) (ec53995_4838_1_1591 p η ec53995_4838_1_984 Bool.false (nat_lit 3276799) (ec53995_4838_1_1502 p η ((ec53995_4838_1_187 p η).2.2.2.2.2.2.1 ((ec53995_4838_1_146 p η).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe η OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le η OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53995_4838_1_1612 p η) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4838_1_39 p) η).2.2.2.2.2.1 (ec53995_4838_1_32 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec53995_4838_1_92 (ec53995_4838_1_706 p η) (Nat.add ec53995_4838_1_299 ec53995_4838_1_693) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4838_1_1612 p η) (nat_lit 0) (ec53995_4838_1_140 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4838_1_1611 p η)) (ec53995_4838_1_1616 p η (nat_lit 1) (ec53995_4838_1_1612 p η) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53995_4838_1_1622 p η)) (nat_lit 1) ((by decide +kernel)) (ec53995_4838_1_1619 p η ec53995_4838_1_299 ec53995_4838_1_693 Bool.false Bool.true (ec53995_4838_1_1607 p η (ec53995_4838_1_375 p) (nat_lit 0) ec53995_4838_1_277 (ec53995_4838_1_1597 p η) (ec53995_4838_1_1593 p η ec53995_4838_1_41 (ec53995_4838_1_375 p) (ec53995_4838_1_1613 p η) (ec53995_4838_1_1598 p η)) (ec53995_4838_1_85 p ec53995_4838_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 100))).1) (ec53995_4838_1_1619 p η ec53995_4838_1_280 ec53995_4838_1_580 Bool.false Bool.true (ec53995_4838_1_1607 p η η (nat_lit 0) ec53995_4838_1_203 (ec53995_4838_1_1597 p η) (ec53995_4838_1_1593 p η ec53995_4838_1_12 η (ec53995_4838_1_1610 p η) (ec53995_4838_1_1587 p η)) hη) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4838_1_1611 p η) (ec53995_4838_1_1621 p η) (ec53995_4838_1_1592 p η) ec53995_4838_1_423 ec53995_4838_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4838_1_1611 p η) (ec53995_4838_1_375 p) η ec53995_4838_1_278 ec53995_4838_1_226 (ec53995_4838_1_1616 p η ec53995_4838_1_41 (ec53995_4838_1_375 p) (ec53995_4838_1_1613 p η) (ec53995_4838_1_1598 p η)) (ec53995_4838_1_1616 p η ec53995_4838_1_12 η (ec53995_4838_1_1610 p η) (ec53995_4838_1_1587 p η))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_1611 p η) (ec53995_4838_1_1612 p η) ec53995_4838_1_177 (nat_lit 2) (ec53995_4838_1_1593 p η (nat_lit 1) (ec53995_4838_1_1612 p η) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53995_4838_1_1622 p η))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53995_4838_1_1592 p η) (ec53995_4838_1_1621 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53995_4838_1_1592 p η) (ec53995_4838_1_1621 p η)) (ec53995_4838_1_1605 p η) (ec53995_4838_1_1620 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec53995_4838_1_58 p) (ec53995_4838_1_1592 p η) (ec53995_4838_1_1621 p η) (ec53995_4838_1_1605 p η) (ec53995_4838_1_1620 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53995_4838_1_58 p) (nat_lit 2) (ec53995_4838_1_1612 p η) (ec53995_4838_1_1617 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_4838_1_237 p (ec53995_4838_1_1612 p η)) (ec53995_4838_1_1617 p η) (ec53995_4838_1_1590 p η) (ec53995_4838_1_84 p (ec53995_4838_1_1612 p η) (ec53995_4838_1_331 p) (ec53995_4838_1_1606 p η) (ec53995_4838_1_1590 p η) (ec53995_4838_1_81 p) (ec53995_4838_1_1603 p η) (ec53995_4838_1_82 p (ec53995_4838_1_331 p) (ec53995_4838_1_286 η) (ec53995_4838_1_1595 p η) (ec53995_4838_1_1608 p η))) (ec53995_4838_1_283 p η (ec53995_4838_1_58 p) (ec53995_4838_1_1606 p η) (ec53995_4838_1_331 p) (ec53995_4838_1_1590 p η) (ec53995_4838_1_1603 p η) (ec53995_4838_1_81 p) (ec53995_4838_1_358 p η (ec53995_4838_1_331 p) (ec53995_4838_1_1595 p η) (ec53995_4838_1_1599 p η))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec53995_4838_1_58 p) (ec53995_4838_1_375 p) η (ec53995_4838_1_537 p) (ec53995_4838_1_1602 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53995_4838_1_537 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53995_4838_1_237 p η) (ec53995_4838_1_1602 p η) (ec53995_4838_1_1595 p η) (ec53995_4838_1_84 p η (ec53995_4838_1_331 p) (ec53995_4838_1_286 η) (ec53995_4838_1_1595 p η) (ec53995_4838_1_81 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (ec53995_4838_1_1608 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge η (ec53995_4838_1_58 p) (ec53995_4838_1_286 η) (ec53995_4838_1_331 p) (ec53995_4838_1_1595 p η) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single η) (ec53995_4838_1_81 p) (ec53995_4838_1_1599 p η)))) (ec53995_4838_1_1171 p)) (ec53995_4838_1_1333 p η (ec53995_4838_1_1583 p η ec53995_4838_1_1014 ec53995_4838_1_1029 Bool.true Bool.true (ec53995_4838_1_1583 p η ec53995_4838_1_825 ec53995_4838_1_965 Bool.true Bool.false (ec53995_4838_1_1586 p η (ec53995_4838_1_398 p) (ec53995_4838_1_1585 p η) ec53995_4838_1_547 ec53995_4838_1_573 (ec53995_4838_1_1596 p η ec53995_4838_1_308 (ec53995_4838_1_398 p) (ec53995_4838_1_1604 p η) (ec53995_4838_1_1615 p η)) (ec53995_4838_1_1588 p η ec53995_4838_1_321 (ec53995_4838_1_1585 p η) (ec53995_4838_1_1072 p η) (ec53995_4838_1_1113 p η)) (ec53995_4838_1_1625 p η h)) (ec53995_4838_1_1461 p η)) (ec53995_4838_1_1388 p η (ec53995_4838_1_1583 p η ec53995_4838_1_801 ec53995_4838_1_764 Bool.false Bool.true (ec53995_4838_1_1124 p η (ec53995_4838_1_1600 p η) (ec53995_4838_1_1605 p η) ec53995_4838_1_509 ec53995_4838_1_557 (ec53995_4838_1_1596 p η ec53995_4838_1_191 (ec53995_4838_1_1600 p η) (ec53995_4838_1_994 p η) (ec53995_4838_1_1200 p η)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4838_1_1109 p η) (ec53995_4838_1_1617 p η) ec53995_4838_1_533 (nat_lit 2) (ec53995_4838_1_1588 p η ec53995_4838_1_246 (ec53995_4838_1_1617 p η) (ec53995_4838_1_1033 p η) (ec53995_4838_1_1191 p η))) (ec53995_4838_1_1042 p η)) (ec53995_4838_1_1586 p η (ec53995_4838_1_567 p) (ec53995_4838_1_398 p) ec53995_4838_1_415 ec53995_4838_1_559 (ec53995_4838_1_1121 p η (ec53995_4838_1_537 p) ec53995_4838_1_395 (nat_lit 2) (ec53995_4838_1_1596 p η ec53995_4838_1_26 (ec53995_4838_1_537 p) (ec53995_4838_1_691 p η) (ec53995_4838_1_1225 p η))) (ec53995_4838_1_1588 p η ec53995_4838_1_308 (ec53995_4838_1_398 p) (ec53995_4838_1_1604 p η) (ec53995_4838_1_1615 p η)) h_1))))))))))))) (ec53995_4838_1_1171 p)))))))))))))))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Therefore split-input widths are in range of the fan estimate. -/
theorem width_le_Q_q846_oai (hη : 0 ≤ η) (hη' : η ≤ (p.B : ℝ) ^ 402) :
    ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 ≤ Q p := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53995_4838_1_867 p η) (ec53995_4838_1_398 p)) (ec53995_4838_1_1626 p η hη hη'))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.width_le_Q_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.width_le_Q_q846_oai
