-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.ec57982_10032_1_3445_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:58:07.213372+00:00
-- url     : https://prove2.me/submissions/e6c2a7ec-2540-4d4e-aaf3-02bf098ba891

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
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
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Definitions.hex_bf.hex_90.Def_OAIQ846ER038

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

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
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
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Cuts
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Localize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localize a high seed's first factors

Re-split each distinct shared first factor, separately in each lane.
For estimates we can simply fix a sufficiently large, polynomial, fan
parameter; the width after this step only has to be polylog in multiplicity
(note we don't change the observable, whose width must remain polylog
in **precision**).
-/

noncomputable section

/-!
## Fan for re-splitting a seed's first packet

Its middle bin isolates the open sector containing the original angle.
This serves the same purpose as the fan in "Localizing the bits" (line 8317);
the two sector cuts suffice since we also cut first along the vertical.
-/

/-!
## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step.
-/

/-!
## Re-splitting preserves the seed's geometric payload

The localized first factor uses only the middle piece. This is safe because the product
of any discarded piece with the anchor has spectrum missing all endpoints, by separation
(`pass_mul_y`). Cf. (a:bitanchor).
-/

/-!
## Precision for re-splitting

Numerical bounds used to strengthen a high seed's wall.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open Filter

private theorem ec57982_10032_1_74 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec57982_10032_1_99 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec57982_10032_1_74 (nat_lit 0)

private theorem ec57982_10032_1_105 :
    ∀ (C : Nat) (y a b c : Real), @Eq Real (ec57982_10032_1_78 C) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) c :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec57982_10032_1_78 C)

private theorem ec57982_10032_1_113 :
    ∀ (C : Nat), @Eq Real (ec57982_10032_1_78 C) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec57982_10032_1_78 C)

private theorem ec57982_10032_1_136 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec57982_10032_1_55 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec57982_10032_1_55

private theorem ec57982_10032_1_145 :
    ∀ (C : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec57982_10032_1_78 C)

private theorem ec57982_10032_1_146 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec57982_10032_1_99 (nat_lit 1)

private theorem ec57982_10032_1_165 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec57982_10032_1_99 (nat_lit 64)

private theorem ec57982_10032_1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_178 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_191 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_192 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec57982_10032_1_151 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec57982_10032_1_151 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec57982_10032_1_151

private theorem ec57982_10032_1_195 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_197 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_198 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec57982_10032_1_114 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_199 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 404) ec57982_10032_1_98 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_204 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_205 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 244) ec57982_10032_1_90 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_209 :
    @Eq Real ec57982_10032_1_151 ec57982_10032_1_151 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec57982_10032_1_151

private theorem ec57982_10032_1_212 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_214 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s ec57982_10032_1_114 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_215 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_227 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s ec57982_10032_1_90 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_233 :
    ∀ (C : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) C ec57982_10032_1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast C) (@Nat.cast Real Real.instNatCast ec57982_10032_1_82)) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add C ec57982_10032_1_82

private theorem ec57982_10032_1_239 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_242 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s ec57982_10032_1_98 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_252 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_296 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s ec57982_10032_1_237 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_313 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_237 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_321 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_237 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_356 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_358 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec57982_10032_1_237 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_539 :
    @LE.le Real Real.instLE ec57982_10032_1_274 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec57982_10032_1_274 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec57982_10032_1_540 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_549 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_726 :
    ∀ (C : Nat), @Eq Real (ec57982_10032_1_690 C) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_690 C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec57982_10032_1_690 C)

private theorem ec57982_10032_1_731 :
    ∀ (C : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_708 C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec57982_10032_1_708 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec57982_10032_1_708 C)

private theorem ec57982_10032_1_736 :
    ∀ (C : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec57982_10032_1_708 C)) (ec57982_10032_1_708 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec57982_10032_1_708 C)

private theorem ec57982_10032_1_858 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec57982_10032_1_291) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) ec57982_10032_1_151)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec57982_10032_1_291 ec57982_10032_1_151 Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec57982_10032_1_82)

private theorem ec57982_10032_1_877 :
    ∀ (C : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec57982_10032_1_859 C) → @LE.le Real Real.instLE y (ec57982_10032_1_859 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec57982_10032_1_859 C)

private theorem ec57982_10032_1_894 :
    ∀ (C : Nat), @LE.le Real Real.instLE (ec57982_10032_1_859 C) (ec57982_10032_1_859 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec57982_10032_1_859 C)

private theorem ec57982_10032_1_901 :
    ∀ (C : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec57982_10032_1_859 C) → @LE.le Real Real.instLE x (ec57982_10032_1_859 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec57982_10032_1_859 C)

private theorem ec57982_10032_1_918 :
    ∀ (C : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_859 C) → @LT.lt Real Real.instLT (ec57982_10032_1_859 C) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_859 C)

private theorem ec57982_10032_1_919 :
    ∀ (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec57982_10032_1_859 C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec57982_10032_1_859 C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec57982_10032_1_859 C)

private theorem ec57982_10032_1_923 :
    ∀ (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec57982_10032_1_859 C) n x → @LT.lt Real Real.instLT (ec57982_10032_1_859 C) x :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec57982_10032_1_859 C)

private theorem ec57982_10032_1_924 :
    ∀ (C : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec57982_10032_1_859 C) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec57982_10032_1_859 C)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec57982_10032_1_859 C)) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec57982_10032_1_859 C) (nat_lit 1048576)

private theorem ec57982_10032_1_929 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_124 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C)

private theorem ec57982_10032_1_947 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_124 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C)

private theorem ec57982_10032_1_962 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C) ec57982_10032_1_124 (ec57982_10032_1_767 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C)

private theorem ec57982_10032_1_1020 :
    @LE.le Real Real.instLE ec57982_10032_1_1012 ec57982_10032_1_1012 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec57982_10032_1_1012

private theorem ec57982_10032_1_1045 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec57982_10032_1_756) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec57982_10032_1_151)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec57982_10032_1_756 ec57982_10032_1_151 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec57982_10032_1_1055 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 n x → @LT.lt Real Real.instLT ec57982_10032_1_1012 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true ec57982_10032_1_1012

private theorem ec57982_10032_1_1056 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec57982_10032_1_1012 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec57982_10032_1_1012) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec57982_10032_1_1012) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec57982_10032_1_1012 (nat_lit 1048576)

private theorem ec57982_10032_1_1061 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012 → @LT.lt Real Real.instLT ec57982_10032_1_1012 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012

private theorem ec57982_10032_1_1064 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true ec57982_10032_1_1012

private theorem ec57982_10032_1_1224 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 583888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 583888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 583888) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_201 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027

private theorem ec57982_10032_1_1227 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 583888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 583888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 583888) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_201 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027

private theorem ec57982_10032_1_1230 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027 ec57982_10032_1_201 ec57982_10032_1_1027 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027

private theorem ec57982_10032_1_1232 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 583888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 583888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 583888) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027

private theorem ec57982_10032_1_1239 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1226 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1226 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_10032_1_1226

private theorem ec57982_10032_1_1240 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1226 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1226 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1226

private theorem ec57982_10032_1_1243 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1226 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1226 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_10032_1_1226

private theorem ec57982_10032_1_1259 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 ec57982_10032_1_131 ec57982_10032_1_1181 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181

private theorem ec57982_10032_1_1260 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181

private theorem ec57982_10032_1_1265 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181

private theorem ec57982_10032_1_1270 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1263

private theorem ec57982_10032_1_1282 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1263 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_10032_1_1263

private theorem ec57982_10032_1_1290 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1231 C) ec57982_10032_1_114 (ec57982_10032_1_1231 C) :=
  fun (C : Nat) ↦ ec57982_10032_1_214 (ec57982_10032_1_1231 C)

private theorem ec57982_10032_1_1298 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1231 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1231 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_114 d) :=
  fun (C : Nat) ↦ ec57982_10032_1_178 (ec57982_10032_1_1231 C)

private theorem ec57982_10032_1_1302 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1231 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1231 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_114 d) :=
  fun (C : Nat) ↦ ec57982_10032_1_239 (ec57982_10032_1_1231 C)

private theorem ec57982_10032_1_1363 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_114 d) :=
  ec57982_10032_1_178 ec57982_10032_1_1283

private theorem ec57982_10032_1_1373 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283 ec57982_10032_1_114 ec57982_10032_1_1283 :=
  ec57982_10032_1_214 ec57982_10032_1_1283

private theorem ec57982_10032_1_1376 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_114 d) :=
  ec57982_10032_1_239 ec57982_10032_1_1283

private theorem ec57982_10032_1_1387 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262 ec57982_10032_1_329 ec57982_10032_1_1262 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262

private theorem ec57982_10032_1_1393 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19410000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19410000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_329 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262

private theorem ec57982_10032_1_1395 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19410000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19410000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262

private theorem ec57982_10032_1_1397 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19410000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19410000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_329 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262

private theorem ec57982_10032_1_1401 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1394 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1394 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_10032_1_1394

private theorem ec57982_10032_1_1403 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1394 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1394 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1394 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_10032_1_1394

private theorem ec57982_10032_1_1404 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1394

private theorem ec57982_10032_1_1405 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1394 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1394 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_10032_1_1394

private theorem ec57982_10032_1_1406 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1394 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_10032_1_1394

private theorem ec57982_10032_1_1412 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307

private theorem ec57982_10032_1_1414 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311 ec57982_10032_1_202 ec57982_10032_1_1311 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311

private theorem ec57982_10032_1_1418 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_202 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311

private theorem ec57982_10032_1_1423 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311

private theorem ec57982_10032_1_1424 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307 ec57982_10032_1_170 ec57982_10032_1_1307 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307

private theorem ec57982_10032_1_1431 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_202 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311

private theorem ec57982_10032_1_1432 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_170 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307

private theorem ec57982_10032_1_1433 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_170 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307

private theorem ec57982_10032_1_1440 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1436 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1436 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_10032_1_1436

private theorem ec57982_10032_1_1441 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1420 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1420 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1420

private theorem ec57982_10032_1_1442 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1420 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1420 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_10032_1_1420

private theorem ec57982_10032_1_1443 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1420 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1420 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_10032_1_1420

private theorem ec57982_10032_1_1444 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1436 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1436 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1436

private theorem ec57982_10032_1_1463 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456790016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456790016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456790016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_189 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C)

private theorem ec57982_10032_1_1465 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456790016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456790016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456790016) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C) d t :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C)

private theorem ec57982_10032_1_1467 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456790016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456790016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456790016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_189 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C)

private theorem ec57982_10032_1_1469 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C) ec57982_10032_1_189 (ec57982_10032_1_1345 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C)

private theorem ec57982_10032_1_1473 :
    ∀ (C : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1462 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1462 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_1462 C)

private theorem ec57982_10032_1_1475 :
    ∀ (C : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1462 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1462 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_1462 C)

private theorem ec57982_10032_1_1477 :
    ∀ (C k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1462 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1462 C) (Nat.mul (Nat.succ n) k) s :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_1462 C)

private theorem ec57982_10032_1_1527 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 832) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 832) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_397 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C)

private theorem ec57982_10032_1_1529 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 832) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 832) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_397 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C)

private theorem ec57982_10032_1_1531 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C) ec57982_10032_1_397 (ec57982_10032_1_1464 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C)

private theorem ec57982_10032_1_1534 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 832) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 832) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C) d t :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C)

private theorem ec57982_10032_1_1537 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C) ec57982_10032_1_18 ec57982_10032_1_439 :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C) ec57982_10032_1_18 (ec57982_10032_1_78 C) ec57982_10032_1_439 (ec57982_10032_1_962 C)

private theorem ec57982_10032_1_1539 :
    ∀ (C k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1526 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1526 C) (Nat.mul (Nat.succ n) k) s :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_1526 C)

private theorem ec57982_10032_1_1544 :
    ∀ (C : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1526 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1526 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_1526 C)

private theorem ec57982_10032_1_1545 :
    ∀ (C k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1526 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1526 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1526 C) (Nat.add k l) (Bool.or s t) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_1526 C)

private theorem ec57982_10032_1_1547 :
    ∀ (C : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1526 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1526 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_1526 C)

private theorem ec57982_10032_1_1551 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_484 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_484) :=
  ec57982_10032_1_1404 ec57982_10032_1_151 ec57982_10032_1_484

private theorem ec57982_10032_1_1556 :
    ∀ (C : Nat), @LE.le Real Real.instLE (ec57982_10032_1_663 C) (ec57982_10032_1_859 C) :=
  fun (C : Nat) ↦ ec57982_10032_1_877 C ec57982_10032_1_288 (ec57982_10032_1_663 C) (ec57982_10032_1_894 C)

private theorem ec57982_10032_1_1627 :
    ∀ (C n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1526 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_477 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1526 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_477) :=
  fun (C : Nat) ↦ ec57982_10032_1_1544 C ec57982_10032_1_151 ec57982_10032_1_477

private theorem ec57982_10032_1_1682 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027 ec57982_10032_1_125 ec57982_10032_1_776 :=
  ec57982_10032_1_1232 ec57982_10032_1_125 ec57982_10032_1_76 ec57982_10032_1_776 ec57982_10032_1_1230

private theorem ec57982_10032_1_1710 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 ec57982_10032_1_69 ec57982_10032_1_461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 ec57982_10032_1_69 ec57982_10032_1_802 ec57982_10032_1_461 ec57982_10032_1_1259

private theorem ec57982_10032_1_1725 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1231 C) ec57982_10032_1_47 ec57982_10032_1_478 :=
  fun (C : Nat) ↦ ec57982_10032_1_195 (ec57982_10032_1_1231 C) ec57982_10032_1_47 (ec57982_10032_1_859 C) ec57982_10032_1_478 (ec57982_10032_1_1290 C)

private theorem ec57982_10032_1_1739 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_756) ec57982_10032_1_1012 :=
  (ec57982_10032_1_1056 ec57982_10032_1_756 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec57982_10032_1_1012 ec57982_10032_1_288 ec57982_10032_1_788 ec57982_10032_1_1020)).1

private theorem ec57982_10032_1_1751 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283 ec57982_10032_1_47 ec57982_10032_1_478 :=
  ec57982_10032_1_195 ec57982_10032_1_1283 ec57982_10032_1_47 ec57982_10032_1_1012 ec57982_10032_1_478 ec57982_10032_1_1373

private theorem ec57982_10032_1_1756 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262 ec57982_10032_1_219 ec57982_10032_1_1016 :=
  ec57982_10032_1_1395 ec57982_10032_1_219 ec57982_10032_1_76 ec57982_10032_1_1016 ec57982_10032_1_1387

private theorem ec57982_10032_1_1765 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311 ec57982_10032_1_122 ec57982_10032_1_1167 :=
  ec57982_10032_1_1423 ec57982_10032_1_122 ec57982_10032_1_72 ec57982_10032_1_1167 ec57982_10032_1_1414

private theorem ec57982_10032_1_1766 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307 ec57982_10032_1_112 ec57982_10032_1_1172 :=
  ec57982_10032_1_1412 ec57982_10032_1_112 ec57982_10032_1_73 ec57982_10032_1_1172 ec57982_10032_1_1424

private theorem ec57982_10032_1_1772 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027 ec57982_10032_1_63 ec57982_10032_1_420 :=
  ec57982_10032_1_1232 ec57982_10032_1_63 ec57982_10032_1_73 ec57982_10032_1_420 ec57982_10032_1_1682

private theorem ec57982_10032_1_1776 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C) ec57982_10032_1_101 (ec57982_10032_1_1228 C) :=
  fun (C : Nat) ↦ ec57982_10032_1_1465 C ec57982_10032_1_101 ec57982_10032_1_75 (ec57982_10032_1_1228 C) (ec57982_10032_1_1469 C)

private theorem ec57982_10032_1_1794 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C) ec57982_10032_1_172 (ec57982_10032_1_1136 C) :=
  fun (C : Nat) ↦ ec57982_10032_1_1534 C ec57982_10032_1_172 (ec57982_10032_1_690 C) (ec57982_10032_1_1136 C) (ec57982_10032_1_1531 C)

private theorem ec57982_10032_1_1811 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262 ec57982_10032_1_111 ec57982_10032_1_772 :=
  ec57982_10032_1_1395 ec57982_10032_1_111 ec57982_10032_1_72 ec57982_10032_1_772 ec57982_10032_1_1756

private theorem ec57982_10032_1_1815 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311 ec57982_10032_1_34 ec57982_10032_1_493 :=
  ec57982_10032_1_1423 ec57982_10032_1_34 ec57982_10032_1_802 ec57982_10032_1_493 ec57982_10032_1_1765

private theorem ec57982_10032_1_1816 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307 ec57982_10032_1_58 ec57982_10032_1_433 :=
  ec57982_10032_1_1412 ec57982_10032_1_58 ec57982_10032_1_802 ec57982_10032_1_433 ec57982_10032_1_1766

private theorem ec57982_10032_1_1821 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C) ec57982_10032_1_36 ec57982_10032_1_501 :=
  fun (C : Nat) ↦ ec57982_10032_1_1465 C ec57982_10032_1_36 (ec57982_10032_1_859 C) ec57982_10032_1_501 (ec57982_10032_1_1776 C)

private theorem ec57982_10032_1_1828 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C) ec57982_10032_1_129 (ec57982_10032_1_770 C) :=
  fun (C : Nat) ↦ ec57982_10032_1_1534 C ec57982_10032_1_129 ec57982_10032_1_291 (ec57982_10032_1_770 C) (ec57982_10032_1_1794 C)

private theorem ec57982_10032_1_1830 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262 ec57982_10032_1_53 ec57982_10032_1_446 :=
  ec57982_10032_1_1395 ec57982_10032_1_53 ec57982_10032_1_75 ec57982_10032_1_446 ec57982_10032_1_1811

private theorem ec57982_10032_1_1840 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_329 (nat_lit 1)) :=
  ec57982_10032_1_1393 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19410000)) ec57982_10032_1_1830

private theorem ec57982_10032_1_1843 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C) ec57982_10032_1_54 ec57982_10032_1_444 :=
  fun (C : Nat) ↦ ec57982_10032_1_1534 C ec57982_10032_1_54 (ec57982_10032_1_78 C) ec57982_10032_1_444 (ec57982_10032_1_1828 C)

private theorem ec57982_10032_1_1852 :
    ∀ (C : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_397 (nat_lit 1)) :=
  fun (C : Nat) ↦ ec57982_10032_1_1529 C (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 832)) (ec57982_10032_1_1843 C)

private theorem ec57982_10032_1_1866 :
    @LT.lt Real Real.instLT ec57982_10032_1_828 ec57982_10032_1_284 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 (Nat.add ec57982_10032_1_525 ec57982_10032_1_330) ec57982_10032_1_828 ec57982_10032_1_284 (Nat.mul (nat_lit 10) ec57982_10032_1_303) (Nat.mul (nat_lit 7) ec57982_10032_1_232) (ec57982_10032_1_1282 ec57982_10032_1_802 ec57982_10032_1_303 (nat_lit 10) (ec57982_10032_1_1265 ec57982_10032_1_69 ec57982_10032_1_802 ec57982_10032_1_461 ec57982_10032_1_1259)) (ec57982_10032_1_1270 ec57982_10032_1_151 ec57982_10032_1_232 (nat_lit 7) (ec57982_10032_1_1260 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec57982_10032_1_1710)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_10032_1_1263 ec57982_10032_1_838 ec57982_10032_1_275 ec57982_10032_1_525 ec57982_10032_1_330 (ec57982_10032_1_1270 ec57982_10032_1_802 ec57982_10032_1_331 (nat_lit 100) (ec57982_10032_1_1260 ec57982_10032_1_69 ec57982_10032_1_802 ec57982_10032_1_461 ec57982_10032_1_1259)) (ec57982_10032_1_1282 ec57982_10032_1_151 ec57982_10032_1_206 (nat_lit 70) (ec57982_10032_1_1265 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec57982_10032_1_1710)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec57982_10032_1_1870 :
    ∀ (C : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_859 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_859 C) (ec57982_10032_1_198 (ec57982_10032_1_1231 C) ec57982_10032_1_1053 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_859 C) (nat_lit 0) ec57982_10032_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_1304 C)) (ec57982_10032_1_1298 C ec57982_10032_1_47 (ec57982_10032_1_859 C) ec57982_10032_1_478 (ec57982_10032_1_1290 C)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_1304 C) ec57982_10032_1_545 ec57982_10032_1_747 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_1304 C) ec57982_10032_1_401 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_1304 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_1304 C)) (ec57982_10032_1_1302 C (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec57982_10032_1_1725 C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_1304 C) ec57982_10032_1_282 (ec57982_10032_1_859 C) ec57982_10032_1_312 ec57982_10032_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_1304 C) ec57982_10032_1_151 ec57982_10032_1_234 (nat_lit 1048576) (ec57982_10032_1_1298 C (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec57982_10032_1_1725 C))) (ec57982_10032_1_1302 C ec57982_10032_1_47 (ec57982_10032_1_859 C) ec57982_10032_1_478 (ec57982_10032_1_1290 C)) (ec57982_10032_1_924 C ec57982_10032_1_151 (ec57982_10032_1_901 C ec57982_10032_1_288 (ec57982_10032_1_663 C) (ec57982_10032_1_894 C))).1)))

private theorem ec57982_10032_1_1871 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012 (ec57982_10032_1_198 ec57982_10032_1_1283 ec57982_10032_1_1053 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012 (nat_lit 0) ec57982_10032_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57982_10032_1_1375) (ec57982_10032_1_1363 ec57982_10032_1_47 ec57982_10032_1_1012 ec57982_10032_1_478 ec57982_10032_1_1373) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_10032_1_1375 ec57982_10032_1_545 ec57982_10032_1_747 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_10032_1_1375 ec57982_10032_1_401 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_10032_1_1375 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57982_10032_1_1375) (ec57982_10032_1_1376 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec57982_10032_1_1751) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_10032_1_1375 ec57982_10032_1_282 ec57982_10032_1_1012 ec57982_10032_1_312 ec57982_10032_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1375 ec57982_10032_1_151 ec57982_10032_1_234 (nat_lit 1048576) (ec57982_10032_1_1363 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec57982_10032_1_1751)) (ec57982_10032_1_1376 ec57982_10032_1_47 ec57982_10032_1_1012 ec57982_10032_1_478 ec57982_10032_1_1373) (ec57982_10032_1_1056 ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec57982_10032_1_1012 ec57982_10032_1_288 ec57982_10032_1_788 ec57982_10032_1_1020)).1)))

private theorem ec57982_10032_1_1874 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1394 (Nat.add ec57982_10032_1_1111 ec57982_10032_1_1625) (Bool.or Bool.true Bool.true) :=
  ec57982_10032_1_1403 ec57982_10032_1_1111 ec57982_10032_1_1625 Bool.true Bool.true (ec57982_10032_1_1405 ec57982_10032_1_1048 Bool.true (nat_lit 12799) (ec57982_10032_1_1401 ec57982_10032_1_254 ec57982_10032_1_153 ec57982_10032_1_565 ec57982_10032_1_700 (ec57982_10032_1_1551 (nat_lit 69) ec57982_10032_1_1840) (ec57982_10032_1_1406 ec57982_10032_1_72 ec57982_10032_1_650 (nat_lit 100) (ec57982_10032_1_1397 ec57982_10032_1_111 ec57982_10032_1_72 ec57982_10032_1_772 ec57982_10032_1_1756)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311 (Nat.add ec57982_10032_1_904 ec57982_10032_1_964) ec57982_10032_1_254 ec57982_10032_1_153 (Nat.mul (nat_lit 69) ec57982_10032_1_376) (Nat.mul (nat_lit 100) ec57982_10032_1_596) (ec57982_10032_1_1440 ec57982_10032_1_151 ec57982_10032_1_376 (nat_lit 69) (ec57982_10032_1_1418 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec57982_10032_1_1815)) (ec57982_10032_1_1444 ec57982_10032_1_72 ec57982_10032_1_596 (nat_lit 100) (ec57982_10032_1_1431 ec57982_10032_1_122 ec57982_10032_1_72 ec57982_10032_1_1167 ec57982_10032_1_1414)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_10032_1_1436 ec57982_10032_1_904 ec57982_10032_1_964 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_10032_1_1436 ec57982_10032_1_254 ec57982_10032_1_838 ec57982_10032_1_421 ec57982_10032_1_621 (ec57982_10032_1_1444 ec57982_10032_1_151 ec57982_10032_1_375 (nat_lit 69) (ec57982_10032_1_1431 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec57982_10032_1_1815)) (ec57982_10032_1_1440 ec57982_10032_1_802 ec57982_10032_1_499 (nat_lit 100) (ec57982_10032_1_1418 ec57982_10032_1_34 ec57982_10032_1_802 ec57982_10032_1_493 ec57982_10032_1_1765)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_10032_1_1436 ec57982_10032_1_895 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57982_10032_1_1436 ec57982_10032_1_802 ec57982_10032_1_72 ec57982_10032_1_425 ec57982_10032_1_593 (ec57982_10032_1_1431 ec57982_10032_1_34 ec57982_10032_1_802 ec57982_10032_1_493 ec57982_10032_1_1765) (ec57982_10032_1_1418 ec57982_10032_1_122 ec57982_10032_1_72 ec57982_10032_1_1167 ec57982_10032_1_1414) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec57982_10032_1_1403 ec57982_10032_1_1153 ec57982_10032_1_1359 Bool.true Bool.false (ec57982_10032_1_1405 ec57982_10032_1_1093 Bool.true (nat_lit 99) (ec57982_10032_1_1401 ec57982_10032_1_256 ec57982_10032_1_147 ec57982_10032_1_576 ec57982_10032_1_754 (ec57982_10032_1_1551 (nat_lit 20493) ec57982_10032_1_1840) (ec57982_10032_1_1406 ec57982_10032_1_76 ec57982_10032_1_709 (nat_lit 3200) (ec57982_10032_1_1397 ec57982_10032_1_219 ec57982_10032_1_76 ec57982_10032_1_1016 ec57982_10032_1_1387)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027 (Nat.add ec57982_10032_1_969 ec57982_10032_1_1005) ec57982_10032_1_256 ec57982_10032_1_147 (Nat.mul (nat_lit 20493) ec57982_10032_1_297) (Nat.mul (nat_lit 3200) ec57982_10032_1_581) (ec57982_10032_1_1239 ec57982_10032_1_151 ec57982_10032_1_297 (nat_lit 20493) (ec57982_10032_1_1227 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 583888)) ec57982_10032_1_1772)) (ec57982_10032_1_1240 ec57982_10032_1_76 ec57982_10032_1_581 (nat_lit 3200) (ec57982_10032_1_1224 ec57982_10032_1_125 ec57982_10032_1_76 ec57982_10032_1_776 ec57982_10032_1_1230)) (nat_lit 3) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_10032_1_1226 ec57982_10032_1_969 ec57982_10032_1_1005 Bool.true Bool.false (ec57982_10032_1_1243 ec57982_10032_1_870 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_10032_1_1226 ec57982_10032_1_256 ec57982_10032_1_142 ec57982_10032_1_522 ec57982_10032_1_567 (ec57982_10032_1_1240 ec57982_10032_1_151 ec57982_10032_1_359 (nat_lit 20493) (ec57982_10032_1_1224 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 583888)) ec57982_10032_1_1772)) (ec57982_10032_1_1239 ec57982_10032_1_73 ec57982_10032_1_504 (nat_lit 12800) (ec57982_10032_1_1227 ec57982_10032_1_63 ec57982_10032_1_73 ec57982_10032_1_420 ec57982_10032_1_1682)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307 (Nat.add ec57982_10032_1_965 ec57982_10032_1_1067) ec57982_10032_1_256 ec57982_10032_1_142 (Nat.mul (nat_lit 20493) ec57982_10032_1_357) (Nat.mul (nat_lit 12800) ec57982_10032_1_559) (ec57982_10032_1_1442 ec57982_10032_1_151 ec57982_10032_1_357 (nat_lit 20493) (ec57982_10032_1_1432 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec57982_10032_1_1816)) (ec57982_10032_1_1441 ec57982_10032_1_73 ec57982_10032_1_559 (nat_lit 12800) (ec57982_10032_1_1433 ec57982_10032_1_112 ec57982_10032_1_73 ec57982_10032_1_1172 ec57982_10032_1_1424)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_10032_1_1420 ec57982_10032_1_965 ec57982_10032_1_1067 Bool.true Bool.false (ec57982_10032_1_1443 ec57982_10032_1_898 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_10032_1_1420 ec57982_10032_1_254 ec57982_10032_1_838 ec57982_10032_1_437 ec57982_10032_1_569 (ec57982_10032_1_1441 ec57982_10032_1_151 ec57982_10032_1_391 (nat_lit 69) (ec57982_10032_1_1433 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec57982_10032_1_1816)) (ec57982_10032_1_1442 ec57982_10032_1_802 ec57982_10032_1_523 (nat_lit 100) (ec57982_10032_1_1432 ec57982_10032_1_58 ec57982_10032_1_802 ec57982_10032_1_433 ec57982_10032_1_1766)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec57982_10032_1_1443 ec57982_10032_1_988 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_10032_1_1420 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec57982_10032_1_802) ec57982_10032_1_161 ec57982_10032_1_609 ec57982_10032_1_670 (ec57982_10032_1_1441 ec57982_10032_1_802 ec57982_10032_1_429 (nat_lit 594) (ec57982_10032_1_1433 ec57982_10032_1_58 ec57982_10032_1_802 ec57982_10032_1_433 ec57982_10032_1_1766)) (ec57982_10032_1_1442 ec57982_10032_1_73 ec57982_10032_1_607 (nat_lit 256) (ec57982_10032_1_1432 ec57982_10032_1_112 ec57982_10032_1_73 ec57982_10032_1_1172 ec57982_10032_1_1424)) ec57982_10032_1_549.1)))))) (ec57982_10032_1_1243 ec57982_10032_1_927 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57982_10032_1_1226 ec57982_10032_1_141 ec57982_10032_1_76 ec57982_10032_1_553 ec57982_10032_1_602 (ec57982_10032_1_1240 ec57982_10032_1_73 ec57982_10032_1_529 (nat_lit 4) (ec57982_10032_1_1224 ec57982_10032_1_63 ec57982_10032_1_73 ec57982_10032_1_420 ec57982_10032_1_1682)) (ec57982_10032_1_1227 ec57982_10032_1_125 ec57982_10032_1_76 ec57982_10032_1_776 ec57982_10032_1_1230) ec57982_10032_1_252)))))) (ec57982_10032_1_1405 ec57982_10032_1_1323 Bool.false (nat_lit 319999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57982_10032_1_1394 ec57982_10032_1_505 ec57982_10032_1_75 ec57982_10032_1_1135 ec57982_10032_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec57982_10032_1_1394 ec57982_10032_1_159 ec57982_10032_1_76 ec57982_10032_1_696 ec57982_10032_1_729 (ec57982_10032_1_1404 ec57982_10032_1_72 ec57982_10032_1_667 (nat_lit 4) (ec57982_10032_1_1393 ec57982_10032_1_111 ec57982_10032_1_72 ec57982_10032_1_772 ec57982_10032_1_1756)) (ec57982_10032_1_1393 ec57982_10032_1_219 ec57982_10032_1_76 ec57982_10032_1_1016 ec57982_10032_1_1387)) (ec57982_10032_1_1397 ec57982_10032_1_53 ec57982_10032_1_75 ec57982_10032_1_446 ec57982_10032_1_1811) ec57982_10032_1_540)))

private theorem ec57982_10032_1_1875 :
    @LT.lt Real Real.instLT ec57982_10032_1_264 ec57982_10032_1_157 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262 (Nat.add ec57982_10032_1_1111 ec57982_10032_1_1625) ec57982_10032_1_264 ec57982_10032_1_157 (Nat.mul (nat_lit 1173) ec57982_10032_1_479) (Nat.mul (nat_lit 128) ec57982_10032_1_561) (ec57982_10032_1_1406 ec57982_10032_1_151 ec57982_10032_1_479 (nat_lit 1173) (ec57982_10032_1_1397 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19410000)) ec57982_10032_1_1830)) (ec57982_10032_1_1404 ec57982_10032_1_75 ec57982_10032_1_561 (nat_lit 128) (ec57982_10032_1_1393 ec57982_10032_1_53 ec57982_10032_1_75 ec57982_10032_1_446 ec57982_10032_1_1811)) (nat_lit 2499) (@Eq.refl Bool Bool.true) ec57982_10032_1_1874

private theorem ec57982_10032_1_1876 :
    ∀ (C : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1462 C) (Nat.add ec57982_10032_1_536 ec57982_10032_1_644) Bool.true :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_1462 C) ec57982_10032_1_264 ec57982_10032_1_157 ec57982_10032_1_536 ec57982_10032_1_644 (ec57982_10032_1_1473 C ec57982_10032_1_151 ec57982_10032_1_385 (nat_lit 1173) (ec57982_10032_1_1467 C (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5456790016)) (ec57982_10032_1_1821 C))) (ec57982_10032_1_1475 C ec57982_10032_1_75 ec57982_10032_1_625 (nat_lit 128) (ec57982_10032_1_1463 C ec57982_10032_1_101 ec57982_10032_1_75 (ec57982_10032_1_1228 C) (ec57982_10032_1_1469 C))) ec57982_10032_1_1875

private theorem ec57982_10032_1_1877 :
    ∀ (C : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1462 C) (Nat.mul (Nat.succ (nat_lit 1048575)) ec57982_10032_1_926) Bool.true :=
  fun (C : Nat) ↦ ec57982_10032_1_1477 C ec57982_10032_1_926 Bool.true (nat_lit 1048575) (ec57982_10032_1_1876 C)

private theorem ec57982_10032_1_1878 :
    ∀ (C : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1462 C) ec57982_10032_1_1008 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1462 C) (Nat.add ec57982_10032_1_1013 ec57982_10032_1_1008) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_1462 C) ec57982_10032_1_1013 ec57982_10032_1_1008 Bool.true Bool.false (ec57982_10032_1_1877 C)

private theorem ec57982_10032_1_1879 :
    ∀ (C : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1462 C) (Nat.add ec57982_10032_1_1013 ec57982_10032_1_1008) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) ↦ ec57982_10032_1_1878 C (ec57982_10032_1_1477 C ec57982_10032_1_956 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_1462 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_75) (ec57982_10032_1_859 C) ec57982_10032_1_645 ec57982_10032_1_443 (ec57982_10032_1_1473 C ec57982_10032_1_75 ec57982_10032_1_604 (nat_lit 1048576) (ec57982_10032_1_1467 C ec57982_10032_1_101 ec57982_10032_1_75 (ec57982_10032_1_1228 C) (ec57982_10032_1_1469 C))) (ec57982_10032_1_1463 C ec57982_10032_1_36 (ec57982_10032_1_859 C) ec57982_10032_1_501 (ec57982_10032_1_1776 C)) (ec57982_10032_1_924 C ec57982_10032_1_75 (ec57982_10032_1_877 C (ec57982_10032_1_257 C) ec57982_10032_1_163 (ec57982_10032_1_1556 C))).1))

private theorem ec57982_10032_1_1880 :
    ∀ (C : Nat), @LT.lt Real Real.instLT ec57982_10032_1_260 (ec57982_10032_1_859 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C) (Nat.add ec57982_10032_1_1013 ec57982_10032_1_1008) ec57982_10032_1_260 (ec57982_10032_1_859 C) (Nat.mul (nat_lit 9609216) ec57982_10032_1_339) (ec57982_10032_1_272 ec57982_10032_1_36) (ec57982_10032_1_1475 C ec57982_10032_1_151 ec57982_10032_1_339 (nat_lit 9609216) (ec57982_10032_1_1463 C (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5456790016)) (ec57982_10032_1_1821 C))) (ec57982_10032_1_1467 C ec57982_10032_1_36 (ec57982_10032_1_859 C) ec57982_10032_1_501 (ec57982_10032_1_1776 C)) (nat_lit 127) (@Eq.refl Bool Bool.true) (ec57982_10032_1_1879 C)

private theorem ec57982_10032_1_1883 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec57982_10032_1_55 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_83 ec57982_10032_1_1001 ec57982_10032_1_1134) (ec57982_10032_1_83 ec57982_10032_1_683 ec57982_10032_1_808)) (ec57982_10032_1_1635 (ec57982_10032_1_83 (ec57982_10032_1_1247 threshold) (ec57982_10032_1_1308 threshold)))) (ec57982_10032_1_84 (ec57982_10032_1_1635 (ec57982_10032_1_83 ec57982_10032_1_1194 ec57982_10032_1_1266)) (ec57982_10032_1_84 (ec57982_10032_1_83 (ec57982_10032_1_1062 C) (ec57982_10032_1_1196 C)) ec57982_10032_1_1613))) m :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ genericMarker.1.2.1.1.1

private theorem ec57982_10032_1_1884 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec57982_10032_1_55 (ec57982_10032_1_84 (ec57982_10032_1_1635 (ec57982_10032_1_83 ec57982_10032_1_1194 ec57982_10032_1_1266)) (ec57982_10032_1_84 (ec57982_10032_1_83 (ec57982_10032_1_1062 C) (ec57982_10032_1_1196 C)) ec57982_10032_1_1613)) m :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ (ec57982_10032_1_1883 C threshold m genericMarker).2

private theorem ec57982_10032_1_1885 :
    ∀ (m : Nat), @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_57 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1061 (ec57982_10032_1_57 m) ec57982_10032_1_1871

private theorem ec57982_10032_1_1890 :
    ∀ (m : Nat), ec57982_10032_1_1195 m → ec57982_10032_1_1195 m :=
  fun (m : Nat) ↦ @ec57982_10032_1_136 ec57982_10032_1_1195 ec57982_10032_1_1264 m

private theorem ec57982_10032_1_1894 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 3) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_57 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1055 (nat_lit 3) (ec57982_10032_1_57 m)

private theorem ec57982_10032_1_1895 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_10032_1_57 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) :=
  fun (m : Nat) ↦ ec57982_10032_1_1064 (nat_lit 2) (ec57982_10032_1_57 m)

private theorem ec57982_10032_1_1896 :
    ∀ (m : Nat), ec57982_10032_1_1090 (ec57982_10032_1_57 m) → ec57982_10032_1_1090 (ec57982_10032_1_57 m) :=
  fun (m : Nat) ↦ @id (ec57982_10032_1_1090 (ec57982_10032_1_57 m))

private theorem ec57982_10032_1_1897 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec57982_10032_1_55 (ec57982_10032_1_84 (ec57982_10032_1_83 (ec57982_10032_1_1062 C) (ec57982_10032_1_1196 C)) ec57982_10032_1_1613) m :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ (ec57982_10032_1_1884 C threshold m genericMarker).2

private theorem ec57982_10032_1_1902 :
    ∀ (m : Nat), @Eq Real (ec57982_10032_1_1893 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec57982_10032_1_1893 m)

private theorem ec57982_10032_1_1904 :
    ∀ (m n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1893 m) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1893 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec57982_10032_1_1893 m)

private theorem ec57982_10032_1_1905 :
    ∀ (m n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LE.le Real Real.instLE (ec57982_10032_1_1881 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec57982_10032_1_1881 m)

private theorem ec57982_10032_1_1909 :
    ∀ (m : Nat) (y a b c : Real), @Eq Real (ec57982_10032_1_1893 m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1893 m) y) c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec57982_10032_1_1893 m)

private theorem ec57982_10032_1_1913 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast C) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true (ec57982_10032_1_57 m) C).2

private theorem ec57982_10032_1_1914 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast C) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec57982_10032_1_57 m) C).2

private theorem ec57982_10032_1_1917 :
    ∀ (m : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec57982_10032_1_1891 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec57982_10032_1_1891 m))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec57982_10032_1_1891 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec57982_10032_1_1891 m))) (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec57982_10032_1_1891 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec57982_10032_1_1891 m)

private theorem ec57982_10032_1_1922 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 2) (ec57982_10032_1_1892 m) → @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_1892 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1055 (nat_lit 2) (ec57982_10032_1_1892 m)

private theorem ec57982_10032_1_1926 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m)

private theorem ec57982_10032_1_1927 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)))))))))))))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_145 C (ec57982_10032_1_1893 m)

private theorem ec57982_10032_1_1928 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m)

private theorem ec57982_10032_1_1933 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1914 C m).1

private theorem ec57982_10032_1_1938 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1913 C m).1

private theorem ec57982_10032_1_1944 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_10032_1_1892 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m)) :=
  fun (m : Nat) ↦ ec57982_10032_1_1064 (nat_lit 1) (ec57982_10032_1_1892 m)

private theorem ec57982_10032_1_1947 :
    ∀ (m : Nat), @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_1892 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1061 (ec57982_10032_1_1892 m) ec57982_10032_1_1871

private theorem ec57982_10032_1_1949 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec57982_10032_1_1891 m))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec57982_10032_1_1891 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec57982_10032_1_1891 m))) (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec57982_10032_1_1891 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (m : Nat) ↦ (ec57982_10032_1_1917 m).2

private theorem ec57982_10032_1_1950 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1914 C m).2.1

private theorem ec57982_10032_1_1951 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec57982_10032_1_57 m) ec57982_10032_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 50))).1

private theorem ec57982_10032_1_1952 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1927 C m).1

private theorem ec57982_10032_1_1953 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1913 C m).2.1

private theorem ec57982_10032_1_1954 :
    ∀ (m : Nat), @Eq Real (ec57982_10032_1_1918 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec57982_10032_1_1918 m)

private theorem ec57982_10032_1_1960 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1892 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1892 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec57982_10032_1_1892 m)).2.1

private theorem ec57982_10032_1_1965 :
    ∀ (m n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec57982_10032_1_1918 m)

private theorem ec57982_10032_1_1968 :
    ∀ (m : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) y) b → @Eq Real x y → @Eq Real a b :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec57982_10032_1_1918 m)

private theorem ec57982_10032_1_1971 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec57982_10032_1_1893 m)).2.1

private theorem ec57982_10032_1_1972 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec57982_10032_1_619 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec57982_10032_1_619 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LE.le Real Real.instLE (ec57982_10032_1_1881 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec57982_10032_1_619 C)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_1905 m (ec57982_10032_1_619 C)

private theorem ec57982_10032_1_1976 :
    ∀ (m : Nat) (y a b c : Real), @Eq Real (ec57982_10032_1_1918 m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) y) c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec57982_10032_1_1918 m)

private theorem ec57982_10032_1_1977 :
    ∀ (m : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) c) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec57982_10032_1_1918 m)

private theorem ec57982_10032_1_1978 :
    ∀ (C m : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LE.le Real Real.instLE (ec57982_10032_1_1881 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast C) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1905 m C).2.2

private theorem ec57982_10032_1_1979 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec57982_10032_1_619 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec57982_10032_1_619 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LE.le Real Real.instLE (ec57982_10032_1_1881 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec57982_10032_1_619 C)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1972 C m).2

private theorem ec57982_10032_1_1980 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1978 C m).1

private theorem ec57982_10032_1_1981 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m)

private theorem ec57982_10032_1_1984 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)))))))))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1927 C m).2.2.2.2

private theorem ec57982_10032_1_1985 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_10032_1_1936 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1936 m)) :=
  fun (m : Nat) ↦ ec57982_10032_1_1064 (nat_lit 0) (ec57982_10032_1_1936 m)

private theorem ec57982_10032_1_1991 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1889 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1889 C m)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)

private theorem ec57982_10032_1_1994 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1936 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1936 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1936 m)

private theorem ec57982_10032_1_1996 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec57982_10032_1_1918 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec57982_10032_1_1918 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec57982_10032_1_151)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec57982_10032_1_1918 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec57982_10032_1_151) :=
  fun (m : Nat) ↦ ec57982_10032_1_165 (ec57982_10032_1_1918 m) ec57982_10032_1_151

private theorem ec57982_10032_1_1997 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)

private theorem ec57982_10032_1_2002 :
    ∀ (m : Nat), (@LE.le Real Real.instLE (ec57982_10032_1_1918 m) ec57982_10032_1_247 → False) → @LT.lt Real Real.instLT ec57982_10032_1_247 (ec57982_10032_1_1918 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec57982_10032_1_1918 m) ec57982_10032_1_247

private theorem ec57982_10032_1_2003 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 1) (ec57982_10032_1_1936 m) → @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_1936 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1055 (nat_lit 1) (ec57982_10032_1_1936 m)

private theorem ec57982_10032_1_2008 :
    ∀ (m : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec57982_10032_1_151 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) ec57982_10032_1_151) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1918 m) c) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec57982_10032_1_1918 m) ec57982_10032_1_151

private theorem ec57982_10032_1_2009 :
    ∀ (m : Nat), @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_1936 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1936 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1061 (ec57982_10032_1_1936 m) ec57982_10032_1_1871

private theorem ec57982_10032_1_2013 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec57982_10032_1_57 m) ec57982_10032_1_120 (@Eq.refl Bool Bool.true)).2

private theorem ec57982_10032_1_2014 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1997 C m).1

private theorem ec57982_10032_1_2015 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec57982_10032_1_619 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1979 C m).2.1

private theorem ec57982_10032_1_2016 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1991 C m).1

private theorem ec57982_10032_1_2017 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec57982_10032_1_57 m) ec57982_10032_1_120 (@Eq.refl Bool Bool.true)).2

private theorem ec57982_10032_1_2021 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1908 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_1908 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1908 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1908 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1908 m) → @LE.le Real Real.instLE (ec57982_10032_1_1908 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1908 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1908 m)))))))))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_145 C (ec57982_10032_1_1908 m)).2.2.2.2

private theorem ec57982_10032_1_2023 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1936 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1936 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1936 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec57982_10032_1_1936 m)).2.1

private theorem ec57982_10032_1_2027 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) :=
  fun (m : Nat) ↦ (ec57982_10032_1_2013 m).1

private theorem ec57982_10032_1_2029 :
    ∀ (m : Nat), @Eq Real (ec57982_10032_1_1995 m) (ec57982_10032_1_1995 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec57982_10032_1_1995 m)

private theorem ec57982_10032_1_2031 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) :=
  fun (m : Nat) ↦ (ec57982_10032_1_2017 m).1

private theorem ec57982_10032_1_2033 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m))) :=
  fun (m : Nat) ↦ (ec57982_10032_1_2013 m).2.1

private theorem ec57982_10032_1_2037 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 0) (ec57982_10032_1_2006 m) → @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_2006 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1055 (nat_lit 0) (ec57982_10032_1_2006 m)

private theorem ec57982_10032_1_2048 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1984 C m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1

private theorem ec57982_10032_1_2054 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1984 C m).2.2.2.2.2.2.1

private theorem ec57982_10032_1_2068 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2052 C m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2052 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2052 C m)

private theorem ec57982_10032_1_2074 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1892 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1892 m)) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_10032_1_78 C) (ec57982_10032_1_1892 m)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1

private theorem ec57982_10032_1_2080 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_1090 (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1896 m (ec57982_10032_1_1890 m (ec57982_10032_1_1897 C threshold m genericMarker).2)

private theorem ec57982_10032_1_2084 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1889 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1991 C m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec57982_10032_1_2085 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1997 C m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec57982_10032_1_2086 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1955 C m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1955 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec57982_10032_1_1955 C m) ec57982_10032_1_94 (@Eq.refl Bool Bool.true)).2

private theorem ec57982_10032_1_2087 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1955 C m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1955 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec57982_10032_1_1955 C m) ec57982_10032_1_94 (@Eq.refl Bool Bool.true)).2

private theorem ec57982_10032_1_2103 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2086 C m).1

private theorem ec57982_10032_1_2104 :
    ∀ (C m : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1924 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1924 C m) (ec57982_10032_1_1931 C m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1931 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1924 C m) (ec57982_10032_1_1931 C m)

private theorem ec57982_10032_1_2115 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2087 C m).1

private theorem ec57982_10032_1_2119 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1955 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2087 C m).2.1

private theorem ec57982_10032_1_2120 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1955 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2086 C m).2.1

private theorem ec57982_10032_1_2121 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 384371280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 384371280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_301 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m)

private theorem ec57982_10032_1_2122 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m) ec57982_10032_1_301 (ec57982_10032_1_2062 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m)

private theorem ec57982_10032_1_2123 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_98 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_204 (ec57982_10032_1_2095 m)

private theorem ec57982_10032_1_2127 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)

private theorem ec57982_10032_1_2135 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m) ec57982_10032_1_98 (ec57982_10032_1_2095 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_242 (ec57982_10032_1_2095 m)

private theorem ec57982_10032_1_2138 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 384371280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 384371280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m)

private theorem ec57982_10032_1_2139 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 384371280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 384371280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_301 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m)

private theorem ec57982_10032_1_2143 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)

private theorem ec57982_10032_1_2145 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_98 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_197 (ec57982_10032_1_2095 m)

private theorem ec57982_10032_1_2146 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2143 C m).1

private theorem ec57982_10032_1_2147 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2127 C m).1

private theorem ec57982_10032_1_2149 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_938 C (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @id (ec57982_10032_1_938 C (ec57982_10032_1_57 m)) (@ec57982_10032_1_136 (ec57982_10032_1_1062 C) (ec57982_10032_1_1196 C) m (ec57982_10032_1_1897 C threshold m genericMarker).1)

private theorem ec57982_10032_1_2154 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2124 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2124 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2124 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2124 m)

private theorem ec57982_10032_1_2156 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2124 m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2124 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2124 m)

private theorem ec57982_10032_1_2158 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2124 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2124 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2124 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2124 m)

private theorem ec57982_10032_1_2159 :
    ∀ (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2124 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2124 m) (Nat.mul (Nat.succ n) k) s :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2124 m)

private theorem ec57982_10032_1_2162 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2124 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2124 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2124 m)

private theorem ec57982_10032_1_2171 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m)))))))))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2127 C m).2.2.2.2

private theorem ec57982_10032_1_2174 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1895 m (ec57982_10032_1_2080 C threshold m genericMarker)

private theorem ec57982_10032_1_2175 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m)))))))))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2143 C m).2.2.2.2

private theorem ec57982_10032_1_2203 :
    ∀ (m : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_1918 m) ec57982_10032_1_247 → @LE.le Real Real.instLE (ec57982_10032_1_2004 m) ec57982_10032_1_1052) → @LT.lt Real Real.instLT ec57982_10032_1_1052 (ec57982_10032_1_2004 m) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_1918 m) ec57982_10032_1_247 → False :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_1918 m) ec57982_10032_1_247) (ec57982_10032_1_2004 m) ec57982_10032_1_1052

private theorem ec57982_10032_1_2207 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) ec57982_10032_1_395 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) (Nat.mul (Nat.succ (nat_lit 99)) ec57982_10032_1_395) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2126 m) ec57982_10032_1_395 Bool.true (nat_lit 99)

private theorem ec57982_10032_1_2215 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (ec57982_10032_1_1924 C m) (ec57982_10032_1_1931 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec57982_10032_1_1931 C m) (ec57982_10032_1_1924 C m) (ec57982_10032_1_1950 C m)

private theorem ec57982_10032_1_2219 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) ec57982_10032_1_547 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) ec57982_10032_1_750 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) (Nat.add ec57982_10032_1_547 ec57982_10032_1_750) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2126 m) ec57982_10032_1_547 ec57982_10032_1_750 Bool.true Bool.false

private theorem ec57982_10032_1_2227 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2171 C m).2.2.2.2.2.2.1

private theorem ec57982_10032_1_2228 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2175 C m).2.2.2.2.2.2.1

private theorem ec57982_10032_1_2229 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1885 m (ec57982_10032_1_1894 m (ec57982_10032_1_2080 C threshold m genericMarker))

private theorem ec57982_10032_1_2235 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec57982_10032_1_859 C) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_919 C (nat_lit 2) (ec57982_10032_1_57 m) (ec57982_10032_1_2149 C threshold m genericMarker)

private theorem ec57982_10032_1_2238 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2132 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_2132 C m) ec57982_10032_1_117)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_2132 C m) ec57982_10032_1_117)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2132 C m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2132 C m) → @LE.le Real Real.instLE (ec57982_10032_1_2132 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_2132 C m) ec57982_10032_1_117) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec57982_10032_1_2132 C m) ec57982_10032_1_117 (@Eq.refl Bool Bool.true)).2

private theorem ec57982_10032_1_2242 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_2132 C m) ec57982_10032_1_117)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2132 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2238 C m).2.1

private theorem ec57982_10032_1_2244 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1944 m (ec57982_10032_1_2174 C threshold m genericMarker)

private theorem ec57982_10032_1_2257 :
    ∀ (C m : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec57982_10032_1_1901 C m) (ec57982_10032_1_2198 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1901 C m) (ec57982_10032_1_2198 C m)) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec57982_10032_1_1901 C m) (ec57982_10032_1_2198 C m)

private theorem ec57982_10032_1_2264 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec57982_10032_1_761 (ec57982_10032_1_2173 C m)) (ec57982_10032_1_2173 C m) Bool.false (nat_lit 10000) (nat_lit 1) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec57982_10032_1_761 (ec57982_10032_1_2173 C m) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))

private theorem ec57982_10032_1_2272 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_321 (ec57982_10032_1_2265 C m)

private theorem ec57982_10032_1_2275 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2262 C m) ec57982_10032_1_90 (ec57982_10032_1_2262 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_227 (ec57982_10032_1_2262 C m)

private theorem ec57982_10032_1_2276 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) d t :=
  fun (C m : Nat) ↦ ec57982_10032_1_356 (ec57982_10032_1_2265 C m)

private theorem ec57982_10032_1_2277 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_313 (ec57982_10032_1_2265 C m)

private theorem ec57982_10032_1_2281 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2262 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2262 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_90 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_212 (ec57982_10032_1_2262 C m)

private theorem ec57982_10032_1_2282 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_296 (ec57982_10032_1_2265 C m)

private theorem ec57982_10032_1_2284 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2262 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2262 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_90 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_191 (ec57982_10032_1_2262 C m)

private theorem ec57982_10032_1_2287 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_10032_1_1932 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec57982_10032_1_1911 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec57982_10032_1_1932 m) (ec57982_10032_1_1911 m) Bool.false (nat_lit 1) (nat_lit 0) (ec57982_10032_1_192 (ec57982_10032_1_1911 m) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec57982_10032_1_2290 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2278 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2278 C m)

private theorem ec57982_10032_1_2292 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2278 C m)

private theorem ec57982_10032_1_2296 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_918 C (ec57982_10032_1_57 m) (ec57982_10032_1_1870 C) (ec57982_10032_1_923 C (nat_lit 3) (ec57982_10032_1_57 m) (ec57982_10032_1_2149 C threshold m genericMarker))

private theorem ec57982_10032_1_2304 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec57982_10032_1_859 C) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_919 C (nat_lit 1) (ec57982_10032_1_1893 m) (ec57982_10032_1_2235 C threshold m genericMarker)

private theorem ec57982_10032_1_2312 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) ec57982_10032_1_555 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) ec57982_10032_1_1140 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add ec57982_10032_1_555 ec57982_10032_1_1140) (Bool.or Bool.false Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2292 C m ec57982_10032_1_555 ec57982_10032_1_1140 Bool.false Bool.false

private theorem ec57982_10032_1_2313 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2031 m (ec57982_10032_1_2229 C threshold m genericMarker)

private theorem ec57982_10032_1_2314 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) ec57982_10032_1_651 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) ec57982_10032_1_1329 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add ec57982_10032_1_651 ec57982_10032_1_1329) (Bool.or Bool.true Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2292 C m ec57982_10032_1_651 ec57982_10032_1_1329 Bool.true Bool.false

private theorem ec57982_10032_1_2325 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1926 m (ec57982_10032_1_1947 m (ec57982_10032_1_1922 m (ec57982_10032_1_2174 C threshold m genericMarker)))

private theorem ec57982_10032_1_2330 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_918 C (ec57982_10032_1_1893 m) (ec57982_10032_1_1870 C) (ec57982_10032_1_923 C (nat_lit 2) (ec57982_10032_1_1893 m) (ec57982_10032_1_2235 C threshold m genericMarker))

private theorem ec57982_10032_1_2331 :
    ∀ (m : Nat), @LE.le Real Real.instLE (ec57982_10032_1_1911 m) (ec57982_10032_1_1932 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec57982_10032_1_1932 m) (ec57982_10032_1_1911 m) (ec57982_10032_1_2287 m)

private theorem ec57982_10032_1_2335 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (ec57982_10032_1_859 C) (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_923 C (nat_lit 1) (ec57982_10032_1_1918 m) (ec57982_10032_1_2304 C threshold m genericMarker)

private theorem ec57982_10032_1_2344 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2340 C m) ec57982_10032_1_237 (ec57982_10032_1_2340 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_296 (ec57982_10032_1_2340 C m)

private theorem ec57982_10032_1_2346 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2340 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2340 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_321 (ec57982_10032_1_2340 C m)

private theorem ec57982_10032_1_2349 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2340 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2340 C m) d t :=
  fun (C m : Nat) ↦ ec57982_10032_1_356 (ec57982_10032_1_2340 C m)

private theorem ec57982_10032_1_2350 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2340 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2340 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_313 (ec57982_10032_1_2340 C m)

private theorem ec57982_10032_1_2354 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2348 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2348 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2348 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2348 C m)

private theorem ec57982_10032_1_2357 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m) ec57982_10032_1_231 ec57982_10032_1_1357 :=
  fun (m : Nat) ↦ ec57982_10032_1_2138 m ec57982_10032_1_231 (ec57982_10032_1_2004 m) ec57982_10032_1_1357 (ec57982_10032_1_2122 m)

private theorem ec57982_10032_1_2365 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2348 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2348 C m)

private theorem ec57982_10032_1_2381 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1928 m (ec57982_10032_1_2330 C threshold m genericMarker)

private theorem ec57982_10032_1_2387 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m) ec57982_10032_1_8 (ec57982_10032_1_1958 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_215 (ec57982_10032_1_2095 m) ec57982_10032_1_8 (ec57982_10032_1_1941 m) (ec57982_10032_1_1958 m) (ec57982_10032_1_2135 m)

private theorem ec57982_10032_1_2388 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ (ec57982_10032_1_1979 C m).1 (ec57982_10032_1_2330 C threshold m genericMarker)

private theorem ec57982_10032_1_2411 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_918 C (ec57982_10032_1_1918 m) (ec57982_10032_1_1870 C) (ec57982_10032_1_2335 C threshold m genericMarker)

private theorem ec57982_10032_1_2415 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1971 m (ec57982_10032_1_2381 C threshold m genericMarker)

private theorem ec57982_10032_1_2431 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2048 C m (ec57982_10032_1_2381 C threshold m genericMarker)

private theorem ec57982_10032_1_2443 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec57982_10032_1_1915 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec57982_10032_1_1901 C m))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec57982_10032_1_1915 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec57982_10032_1_1901 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_146 (ec57982_10032_1_1915 C m) (ec57982_10032_1_1901 C m) (ec57982_10032_1_2388 C threshold m genericMarker)

private theorem ec57982_10032_1_2446 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2016 C m (ec57982_10032_1_2229 C threshold m genericMarker) (ec57982_10032_1_1938 C m (ec57982_10032_1_2229 C threshold m genericMarker))

private theorem ec57982_10032_1_2452 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m) ec57982_10032_1_115 ec57982_10032_1_862 :=
  fun (m : Nat) ↦ ec57982_10032_1_2138 m ec57982_10032_1_115 ec57982_10032_1_802 ec57982_10032_1_862 (ec57982_10032_1_2357 m)

private theorem ec57982_10032_1_2462 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m)

private theorem ec57982_10032_1_2463 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m)

private theorem ec57982_10032_1_2464 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_727 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m)

private theorem ec57982_10032_1_2466 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_727 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m)

private theorem ec57982_10032_1_2468 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2465 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2465 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2465 C m)

private theorem ec57982_10032_1_2469 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2465 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2465 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2465 C m)

private theorem ec57982_10032_1_2471 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2465 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2465 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2465 C m)

private theorem ec57982_10032_1_2472 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2465 C m)

private theorem ec57982_10032_1_2473 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2465 C m)

private theorem ec57982_10032_1_2474 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2465 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2465 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2465 C m)

private theorem ec57982_10032_1_2476 :
    ∀ (C m l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) ec57982_10032_1_1277 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.add ec57982_10032_1_1277 l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2473 C m ec57982_10032_1_1277

private theorem ec57982_10032_1_2478 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2014 C m (ec57982_10032_1_2296 C threshold m genericMarker) (ec57982_10032_1_1933 C m (ec57982_10032_1_2296 C threshold m genericMarker))

private theorem ec57982_10032_1_2482 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_345 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)

private theorem ec57982_10032_1_2486 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)

private theorem ec57982_10032_1_2487 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)

private theorem ec57982_10032_1_2488 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_345 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)

private theorem ec57982_10032_1_2491 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2485 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2485 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2485 C m)

private theorem ec57982_10032_1_2492 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2485 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2485 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2485 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2485 C m)

private theorem ec57982_10032_1_2494 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2485 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2485 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2485 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2485 C m)

private theorem ec57982_10032_1_2496 :
    ∀ (m : Nat), @Eq Real (ec57982_10032_1_1989 m) (ec57982_10032_1_1918 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec57982_10032_1_1989 m) (ec57982_10032_1_1918 m) (ec57982_10032_1_1989 m) (ec57982_10032_1_1976 m ec57982_10032_1_151 (ec57982_10032_1_1989 m) ec57982_10032_1_151 (ec57982_10032_1_1989 m) (ec57982_10032_1_1954 m) ec57982_10032_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec57982_10032_1_1989 m))) (ec57982_10032_1_1954 m)

private theorem ec57982_10032_1_2505 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) ec57982_10032_1_110 (ec57982_10032_1_2208 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2276 C m ec57982_10032_1_110 (ec57982_10032_1_1893 m) (ec57982_10032_1_2208 C m) (ec57982_10032_1_2282 C m)

private theorem ec57982_10032_1_2511 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2262 C m) ec57982_10032_1_23 (ec57982_10032_1_2109 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_175 (ec57982_10032_1_2262 C m) ec57982_10032_1_23 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2109 C m) (ec57982_10032_1_2275 C m)

private theorem ec57982_10032_1_2514 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m) ec57982_10032_1_4 ec57982_10032_1_511 :=
  fun (m : Nat) ↦ ec57982_10032_1_2138 m ec57982_10032_1_4 ec57982_10032_1_274 ec57982_10032_1_511 (ec57982_10032_1_2452 m)

private theorem ec57982_10032_1_2526 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2085 C m (ec57982_10032_1_2478 C threshold m genericMarker)

private theorem ec57982_10032_1_2527 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)

private theorem ec57982_10032_1_2528 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_665 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)

private theorem ec57982_10032_1_2529 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_665 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)

private theorem ec57982_10032_1_2530 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)

private theorem ec57982_10032_1_2534 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2531 C m)

private theorem ec57982_10032_1_2535 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2531 C m)

private theorem ec57982_10032_1_2536 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_2531 C m)

private theorem ec57982_10032_1_2537 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2531 C m)

private theorem ec57982_10032_1_2539 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2531 C m)

private theorem ec57982_10032_1_2540 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2531 C m)

private theorem ec57982_10032_1_2543 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m)) ec57982_10032_1_1066 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1941 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_199 (ec57982_10032_1_2095 m) ec57982_10032_1_1066 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1941 m) (nat_lit 0) ec57982_10032_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_2126 m)) (ec57982_10032_1_2123 m ec57982_10032_1_8 (ec57982_10032_1_1941 m) (ec57982_10032_1_1958 m) (ec57982_10032_1_2135 m)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_2544 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (ec57982_10032_1_1893 m) ec57982_10032_1_888 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec57982_10032_1_1893 m)) (Nat.mul n ec57982_10032_1_888) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2534 C m (ec57982_10032_1_1893 m) ec57982_10032_1_888

private theorem ec57982_10032_1_2548 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_301 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec57982_10032_1_2139 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 384371280)) (ec57982_10032_1_2514 m)

private theorem ec57982_10032_1_2553 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)

private theorem ec57982_10032_1_2555 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_749 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)

private theorem ec57982_10032_1_2556 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_749 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)

private theorem ec57982_10032_1_2557 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)

private theorem ec57982_10032_1_2558 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)

private theorem ec57982_10032_1_2559 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)

private theorem ec57982_10032_1_2560 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_762 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)

private theorem ec57982_10032_1_2561 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)

private theorem ec57982_10032_1_2563 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2562 C m)

private theorem ec57982_10032_1_2564 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2562 C m)

private theorem ec57982_10032_1_2565 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)

private theorem ec57982_10032_1_2566 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2554 C m)

private theorem ec57982_10032_1_2567 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2554 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2554 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2554 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2554 C m)

private theorem ec57982_10032_1_2568 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2554 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2554 C m)

private theorem ec57982_10032_1_2570 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2562 C m)

private theorem ec57982_10032_1_2571 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)

private theorem ec57982_10032_1_2572 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2554 C m)

private theorem ec57982_10032_1_2573 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_738 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)

private theorem ec57982_10032_1_2574 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2554 C m)

private theorem ec57982_10032_1_2575 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2554 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2554 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2554 C m)

private theorem ec57982_10032_1_2576 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2554 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2554 C m)

private theorem ec57982_10032_1_2577 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_2562 C m)

private theorem ec57982_10032_1_2578 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)

private theorem ec57982_10032_1_2579 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2562 C m)

private theorem ec57982_10032_1_2580 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2562 C m)

private theorem ec57982_10032_1_2581 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2554 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2554 C m)

private theorem ec57982_10032_1_2582 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2562 C m)

private theorem ec57982_10032_1_2583 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2569 C m)

private theorem ec57982_10032_1_2584 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2569 C m)

private theorem ec57982_10032_1_2585 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2569 C m)

private theorem ec57982_10032_1_2586 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2569 C m)

private theorem ec57982_10032_1_2587 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2569 C m)

private theorem ec57982_10032_1_2588 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2569 C m)

private theorem ec57982_10032_1_2589 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2569 C m)

private theorem ec57982_10032_1_2590 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2569 C m)

private theorem ec57982_10032_1_2591 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2569 C m)

private theorem ec57982_10032_1_2595 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) ec57982_10032_1_802 ec57982_10032_1_815 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_802) (Nat.mul n ec57982_10032_1_815) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2588 C m ec57982_10032_1_802 ec57982_10032_1_815

private theorem ec57982_10032_1_2597 :
    ∀ (C m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (ec57982_10032_1_1893 m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1893 m) y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2582 C m (ec57982_10032_1_1893 m)

private theorem ec57982_10032_1_2600 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) (Nat.add (nat_lit 0) ec57982_10032_1_225) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2126 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) (nat_lit 0) ec57982_10032_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2126 m)) (ec57982_10032_1_2145 m (nat_lit 1) (ec57982_10032_1_1893 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec57982_10032_1_2387 m))

private theorem ec57982_10032_1_2614 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2340 C m) ec57982_10032_1_110 (ec57982_10032_1_2315 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2349 C m ec57982_10032_1_110 (ec57982_10032_1_1941 m) (ec57982_10032_1_2315 C m) (ec57982_10032_1_2344 C m)

private theorem ec57982_10032_1_2618 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) ec57982_10032_1_19 (ec57982_10032_1_2066 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2276 C m ec57982_10032_1_19 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2066 C m) (ec57982_10032_1_2505 C m)

private theorem ec57982_10032_1_2621 :
    ∀ (m : Nat), @Eq Real (ec57982_10032_1_1995 m) (ec57982_10032_1_1988 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1968 m ec57982_10032_1_291 ec57982_10032_1_244 (ec57982_10032_1_1995 m) (ec57982_10032_1_1988 m) (ec57982_10032_1_2029 m) (ec57982_10032_1_1965 m (nat_lit 5) ec57982_10032_1_151 (ec57982_10032_1_1918 m) (ec57982_10032_1_2496 m)) ec57982_10032_1_858

private theorem ec57982_10032_1_2653 :
    ∀ (C m : Nat), @Eq Real (ec57982_10032_1_1974 m (ec57982_10032_1_690 C)) (ec57982_10032_1_1973 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec57982_10032_1_1974 m (ec57982_10032_1_690 C)) (ec57982_10032_1_1973 C m) (ec57982_10032_1_2022 C m) (ec57982_10032_1_1976 m (ec57982_10032_1_690 C) (ec57982_10032_1_1989 m) (ec57982_10032_1_989 C) (ec57982_10032_1_2022 C m) (ec57982_10032_1_1954 m) (ec57982_10032_1_726 C) (ec57982_10032_1_2008 m (ec57982_10032_1_989 C) (ec57982_10032_1_989 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec57982_10032_1_989 C)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec57982_10032_1_690 C) (ec57982_10032_1_1918 m) (ec57982_10032_1_989 C) (ec57982_10032_1_1989 m) (ec57982_10032_1_2022 C m) (ec57982_10032_1_726 C) (ec57982_10032_1_1954 m) (ec57982_10032_1_1977 m (ec57982_10032_1_989 C) ec57982_10032_1_151 (ec57982_10032_1_989 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec57982_10032_1_989 C))))

private theorem ec57982_10032_1_2657 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add (nat_lit 0) ec57982_10032_1_577) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2278 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) (nat_lit 0) ec57982_10032_1_577 (ec57982_10032_1_2290 C m) (ec57982_10032_1_2272 C m ec57982_10032_1_110 (ec57982_10032_1_1893 m) (ec57982_10032_1_2208 C m) (ec57982_10032_1_2282 C m))

private theorem ec57982_10032_1_2660 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)

private theorem ec57982_10032_1_2661 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)

private theorem ec57982_10032_1_2663 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)

private theorem ec57982_10032_1_2664 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_789 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)

private theorem ec57982_10032_1_2665 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2662 C m)

private theorem ec57982_10032_1_2666 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2662 C m)

private theorem ec57982_10032_1_2667 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2662 C m)

private theorem ec57982_10032_1_2669 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2662 C m)

private theorem ec57982_10032_1_2670 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_2662 C m)

private theorem ec57982_10032_1_2671 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2662 C m)

private theorem ec57982_10032_1_2672 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2662 C m)

private theorem ec57982_10032_1_2673 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_840) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2667 C m ec57982_10032_1_151 ec57982_10032_1_840

private theorem ec57982_10032_1_2677 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2227 C m (ec57982_10032_1_2147 C m (ec57982_10032_1_2027 m (ec57982_10032_1_2296 C threshold m genericMarker)) (ec57982_10032_1_2115 C m (ec57982_10032_1_2478 C threshold m genericMarker)))

private theorem ec57982_10032_1_2679 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1100 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)

private theorem ec57982_10032_1_2680 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)

private theorem ec57982_10032_1_2681 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)

private theorem ec57982_10032_1_2683 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1100 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)

private theorem ec57982_10032_1_2684 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2682 C m)

private theorem ec57982_10032_1_2685 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_2682 C m)

private theorem ec57982_10032_1_2686 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2682 C m)

private theorem ec57982_10032_1_2687 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2682 C m)

private theorem ec57982_10032_1_2688 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2682 C m)

private theorem ec57982_10032_1_2689 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2682 C m)

private theorem ec57982_10032_1_2690 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2682 C m)

private theorem ec57982_10032_1_2691 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2682 C m)

private theorem ec57982_10032_1_2694 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) ec57982_10032_1_802 ec57982_10032_1_1186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_802) (Nat.mul n ec57982_10032_1_1186) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2686 C m ec57982_10032_1_802 ec57982_10032_1_1186

private theorem ec57982_10032_1_2697 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) (Nat.add ec57982_10032_1_299 ec57982_10032_1_302) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2126 m) (ec57982_10032_1_1939 m) (ec57982_10032_1_1941 m) ec57982_10032_1_299 ec57982_10032_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2126 m) (ec57982_10032_1_1893 m) ec57982_10032_1_182 (nat_lit 100) (ec57982_10032_1_2123 m (nat_lit 1) (ec57982_10032_1_1893 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec57982_10032_1_2387 m))) (ec57982_10032_1_2145 m ec57982_10032_1_8 (ec57982_10032_1_1941 m) (ec57982_10032_1_1958 m) (ec57982_10032_1_2135 m)) (ec57982_10032_1_2033 m)

private theorem ec57982_10032_1_2698 :
    ∀ (C m : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1931 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add (nat_lit 0) ec57982_10032_1_435) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2278 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1931 C m) (nat_lit 0) ec57982_10032_1_435 (ec57982_10032_1_2290 C m) (ec57982_10032_1_2272 C m ec57982_10032_1_19 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2066 C m) (ec57982_10032_1_2505 C m))

private theorem ec57982_10032_1_2701 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2340 C m) ec57982_10032_1_19 (ec57982_10032_1_2098 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2349 C m ec57982_10032_1_19 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2098 C m) (ec57982_10032_1_2614 C m)

private theorem ec57982_10032_1_2702 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) ec57982_10032_1_666 (ec57982_10032_1_2425 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2463 C m ec57982_10032_1_666 (ec57982_10032_1_1973 C m) (ec57982_10032_1_2425 C m) (ec57982_10032_1_2462 C m)

private theorem ec57982_10032_1_2704 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)

private theorem ec57982_10032_1_2706 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1148 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)

private theorem ec57982_10032_1_2707 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1148 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)

private theorem ec57982_10032_1_2708 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)

private theorem ec57982_10032_1_2709 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2710 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2711 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2712 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2713 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2714 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2715 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2716 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2717 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2718 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2705 C m)

private theorem ec57982_10032_1_2719 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) ec57982_10032_1_210 (ec57982_10032_1_2391 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2487 C m ec57982_10032_1_210 (ec57982_10032_1_2198 C m) (ec57982_10032_1_2391 C m) (ec57982_10032_1_2486 C m)

private theorem ec57982_10032_1_2725 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m)) ec57982_10032_1_1497 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2026 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_358 (ec57982_10032_1_2265 C m) ec57982_10032_1_1497 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2026 C m) (nat_lit 0) ec57982_10032_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_2278 C m)) (ec57982_10032_1_2277 C m (nat_lit 1) (ec57982_10032_1_2026 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_2618 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_2727 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_582 (ec57982_10032_1_2497 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2530 C m ec57982_10032_1_582 (ec57982_10032_1_1941 m) (ec57982_10032_1_2497 C m) (ec57982_10032_1_2527 C m)

private theorem ec57982_10032_1_2730 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) ec57982_10032_1_725 (ec57982_10032_1_2532 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2558 C m ec57982_10032_1_725 (ec57982_10032_1_1941 m) (ec57982_10032_1_2532 C m) (ec57982_10032_1_2557 C m)

private theorem ec57982_10032_1_2731 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_693 (ec57982_10032_1_2538 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2561 C m ec57982_10032_1_693 (ec57982_10032_1_1941 m) (ec57982_10032_1_2538 C m) (ec57982_10032_1_2553 C m)

private theorem ec57982_10032_1_2732 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_719 (ec57982_10032_1_2533 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2565 C m ec57982_10032_1_719 (ec57982_10032_1_1973 C m) (ec57982_10032_1_2533 C m) (ec57982_10032_1_2571 C m)

private theorem ec57982_10032_1_2733 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_10032_1_1993 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_727 ec57982_10032_1_618) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2466 C m ec57982_10032_1_618 (ec57982_10032_1_1993 C m) (ec57982_10032_1_2371 C m) (ec57982_10032_1_2702 C m)

private theorem ec57982_10032_1_2734 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) ec57982_10032_1_618 (ec57982_10032_1_2371 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2463 C m ec57982_10032_1_618 (ec57982_10032_1_1993 C m) (ec57982_10032_1_2371 C m) (ec57982_10032_1_2702 C m)

private theorem ec57982_10032_1_2737 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) ec57982_10032_1_100 (ec57982_10032_1_2338 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2487 C m ec57982_10032_1_100 (ec57982_10032_1_1901 C m) (ec57982_10032_1_2338 C m) (ec57982_10032_1_2719 C m)

private theorem ec57982_10032_1_2741 :
    ∀ (C m : Nat), @Eq Real (ec57982_10032_1_1973 C m) (ec57982_10032_1_2161 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_1968 m (ec57982_10032_1_690 C) (ec57982_10032_1_575 C) (ec57982_10032_1_1973 C m) (ec57982_10032_1_2161 C m) (ec57982_10032_1_2653 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec57982_10032_1_1918 m) (ec57982_10032_1_78 C) ec57982_10032_1_291 (ec57982_10032_1_1957 C m) (ec57982_10032_1_1995 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec57982_10032_1_1974 m (ec57982_10032_1_78 C)) (ec57982_10032_1_1957 C m) (ec57982_10032_1_2025 C m) (ec57982_10032_1_1976 m (ec57982_10032_1_78 C) (ec57982_10032_1_1989 m) (ec57982_10032_1_708 C) (ec57982_10032_1_2025 C m) (ec57982_10032_1_1954 m) (ec57982_10032_1_113 C) (ec57982_10032_1_2008 m (ec57982_10032_1_708 C) (ec57982_10032_1_708 C) (ec57982_10032_1_736 C))) (ec57982_10032_1_105 C (ec57982_10032_1_1918 m) (ec57982_10032_1_708 C) (ec57982_10032_1_1989 m) (ec57982_10032_1_2025 C m) (ec57982_10032_1_113 C) (ec57982_10032_1_1954 m) (ec57982_10032_1_1977 m (ec57982_10032_1_708 C) ec57982_10032_1_151 (ec57982_10032_1_708 C) (ec57982_10032_1_731 C)))) (ec57982_10032_1_2029 m)) (ec57982_10032_1_233 C)

private theorem ec57982_10032_1_2746 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_455 (ec57982_10032_1_2434 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2530 C m ec57982_10032_1_455 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2434 C m) (ec57982_10032_1_2727 C m)

private theorem ec57982_10032_1_2747 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) ec57982_10032_1_448 (ec57982_10032_1_2320 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2463 C m ec57982_10032_1_448 (ec57982_10032_1_1918 m) (ec57982_10032_1_2320 C m) (ec57982_10032_1_2734 C m)

private theorem ec57982_10032_1_2748 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_746 (ec57982_10032_1_2617 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2663 C m ec57982_10032_1_746 (ec57982_10032_1_2198 C m) (ec57982_10032_1_2617 C m) (ec57982_10032_1_2661 C m)

private theorem ec57982_10032_1_2749 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) ec57982_10032_1_35 (ec57982_10032_1_2043 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2487 C m ec57982_10032_1_35 (ec57982_10032_1_2267 C m) (ec57982_10032_1_2043 C m) (ec57982_10032_1_2737 C m)

private theorem ec57982_10032_1_2750 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)) (ec57982_10032_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_345 ec57982_10032_1_35) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2482 C m ec57982_10032_1_35 (ec57982_10032_1_2267 C m) (ec57982_10032_1_2043 C m) (ec57982_10032_1_2737 C m)

private theorem ec57982_10032_1_2751 :
    ∀ (C m : Nat), @Eq Real (ec57982_10032_1_2026 C m) (ec57982_10032_1_2041 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add ec57982_10032_1_879 ec57982_10032_1_338) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2278 C m) (ec57982_10032_1_2041 C m) (ec57982_10032_1_2026 C m) ec57982_10032_1_879 ec57982_10032_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2278 C m) (ec57982_10032_1_1893 m) (ec57982_10032_1_1931 C m) ec57982_10032_1_583 ec57982_10032_1_451 (ec57982_10032_1_2277 C m ec57982_10032_1_110 (ec57982_10032_1_1893 m) (ec57982_10032_1_2208 C m) (ec57982_10032_1_2282 C m)) (ec57982_10032_1_2277 C m ec57982_10032_1_19 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2066 C m) (ec57982_10032_1_2505 C m))) (ec57982_10032_1_2272 C m (nat_lit 1) (ec57982_10032_1_2026 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_2618 C m))

private theorem ec57982_10032_1_2754 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_659 (ec57982_10032_1_2475 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2561 C m ec57982_10032_1_659 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2475 C m) (ec57982_10032_1_2731 C m)

private theorem ec57982_10032_1_2755 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) (ec57982_10032_1_2148 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 ec57982_10032_1_659) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2559 C m ec57982_10032_1_659 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2475 C m) (ec57982_10032_1_2731 C m)

private theorem ec57982_10032_1_2756 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) ec57982_10032_1_676 (ec57982_10032_1_2467 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2558 C m ec57982_10032_1_676 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2467 C m) (ec57982_10032_1_2730 C m)

private theorem ec57982_10032_1_2757 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_660 (ec57982_10032_1_2461 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2565 C m ec57982_10032_1_660 (ec57982_10032_1_2189 C m) (ec57982_10032_1_2461 C m) (ec57982_10032_1_2732 C m)

private theorem ec57982_10032_1_2758 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_1018 (ec57982_10032_1_2668 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_1018 (ec57982_10032_1_2189 C m) (ec57982_10032_1_2668 C m) (ec57982_10032_1_2680 C m)

private theorem ec57982_10032_1_2760 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) ec57982_10032_1_318 (ec57982_10032_1_2231 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2463 C m ec57982_10032_1_318 (ec57982_10032_1_1995 m) (ec57982_10032_1_2231 C m) (ec57982_10032_1_2747 C m)

private theorem ec57982_10032_1_2761 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)) (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_665 ec57982_10032_1_340) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2528 C m ec57982_10032_1_340 (ec57982_10032_1_1893 m) (ec57982_10032_1_2395 C m) (ec57982_10032_1_2746 C m)

private theorem ec57982_10032_1_2762 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_340 (ec57982_10032_1_2395 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2530 C m ec57982_10032_1_340 (ec57982_10032_1_1893 m) (ec57982_10032_1_2395 C m) (ec57982_10032_1_2746 C m)

private theorem ec57982_10032_1_2766 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) ec57982_10032_1_211 (ec57982_10032_1_2046 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2463 C m ec57982_10032_1_211 (ec57982_10032_1_1957 C m) (ec57982_10032_1_2046 C m) (ec57982_10032_1_2760 C m)

private theorem ec57982_10032_1_2767 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_1101 (ec57982_10032_1_2700 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_1101 (ec57982_10032_1_2019 C m) (ec57982_10032_1_2700 C m) (ec57982_10032_1_2708 C m)

private theorem ec57982_10032_1_2771 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) ec57982_10032_1_595 (ec57982_10032_1_2451 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2558 C m ec57982_10032_1_595 (ec57982_10032_1_1918 m) (ec57982_10032_1_2451 C m) (ec57982_10032_1_2756 C m)

private theorem ec57982_10032_1_2772 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_552 (ec57982_10032_1_2449 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2561 C m ec57982_10032_1_552 (ec57982_10032_1_1918 m) (ec57982_10032_1_2449 C m) (ec57982_10032_1_2754 C m)

private theorem ec57982_10032_1_2773 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_591 (ec57982_10032_1_2432 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2565 C m ec57982_10032_1_591 (ec57982_10032_1_1993 C m) (ec57982_10032_1_2432 C m) (ec57982_10032_1_2757 C m)

private theorem ec57982_10032_1_2775 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.mul (Nat.succ (nat_lit 99)) ec57982_10032_1_1498) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2472 C m ec57982_10032_1_1498 Bool.false (nat_lit 99) (ec57982_10032_1_2469 C m (ec57982_10032_1_1973 C m) (ec57982_10032_1_1993 C m) ec57982_10032_1_1074 ec57982_10032_1_1024 (ec57982_10032_1_2466 C m ec57982_10032_1_666 (ec57982_10032_1_1973 C m) (ec57982_10032_1_2425 C m) (ec57982_10032_1_2462 C m)) (ec57982_10032_1_2464 C m ec57982_10032_1_618 (ec57982_10032_1_1993 C m) (ec57982_10032_1_2371 C m) (ec57982_10032_1_2702 C m)) (ec57982_10032_1_2015 C m))

private theorem ec57982_10032_1_2776 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) ec57982_10032_1_102 ec57982_10032_1_1182 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2463 C m ec57982_10032_1_102 (ec57982_10032_1_1975 C m) ec57982_10032_1_1182 (ec57982_10032_1_2766 C m)

private theorem ec57982_10032_1_2777 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_229 (ec57982_10032_1_2333 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2530 C m ec57982_10032_1_229 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2333 C m) (ec57982_10032_1_2762 C m)

private theorem ec57982_10032_1_2778 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_704 (ec57982_10032_1_2605 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2663 C m ec57982_10032_1_704 (ec57982_10032_1_1901 C m) (ec57982_10032_1_2605 C m) (ec57982_10032_1_2748 C m)

private theorem ec57982_10032_1_2780 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) ec57982_10032_1_9 ec57982_10032_1_485 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2463 C m ec57982_10032_1_9 ec57982_10032_1_802 ec57982_10032_1_485 (ec57982_10032_1_2776 C m)

private theorem ec57982_10032_1_2781 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_10032_1_1893 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_749 ec57982_10032_1_524) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2556 C m ec57982_10032_1_524 (ec57982_10032_1_1893 m) (ec57982_10032_1_2418 C m) (ec57982_10032_1_2771 C m)

private theorem ec57982_10032_1_2782 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)) (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_749 ec57982_10032_1_524) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2555 C m ec57982_10032_1_524 (ec57982_10032_1_1893 m) (ec57982_10032_1_2418 C m) (ec57982_10032_1_2771 C m)

private theorem ec57982_10032_1_2783 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) ec57982_10032_1_524 (ec57982_10032_1_2418 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2558 C m ec57982_10032_1_524 (ec57982_10032_1_1893 m) (ec57982_10032_1_2418 C m) (ec57982_10032_1_2771 C m)

private theorem ec57982_10032_1_2784 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_490 (ec57982_10032_1_2419 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2561 C m ec57982_10032_1_490 (ec57982_10032_1_1893 m) (ec57982_10032_1_2419 C m) (ec57982_10032_1_2772 C m)

private theorem ec57982_10032_1_2785 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 ec57982_10032_1_490) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2559 C m ec57982_10032_1_490 (ec57982_10032_1_1893 m) (ec57982_10032_1_2419 C m) (ec57982_10032_1_2772 C m)

private theorem ec57982_10032_1_2786 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_506 (ec57982_10032_1_2317 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2565 C m ec57982_10032_1_506 (ec57982_10032_1_2212 C m) (ec57982_10032_1_2317 C m) (ec57982_10032_1_2773 C m)

private theorem ec57982_10032_1_2787 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_118 (ec57982_10032_1_2308 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2530 C m ec57982_10032_1_118 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2308 C m) (ec57982_10032_1_2777 C m)

private theorem ec57982_10032_1_2788 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_994 (ec57982_10032_1_2619 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_994 (ec57982_10032_1_2212 C m) (ec57982_10032_1_2619 C m) (ec57982_10032_1_2758 C m)

private theorem ec57982_10032_1_2789 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_727 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2464 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419103236400)) (ec57982_10032_1_2780 C m)

private theorem ec57982_10032_1_2794 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_59 (ec57982_10032_1_2160 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2530 C m ec57982_10032_1_59 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2160 C m) (ec57982_10032_1_2787 C m)

private theorem ec57982_10032_1_2795 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_323 (ec57982_10032_1_2241 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2565 C m ec57982_10032_1_323 (ec57982_10032_1_1918 m) (ec57982_10032_1_2241 C m) (ec57982_10032_1_2786 C m)

private theorem ec57982_10032_1_2796 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) (ec57982_10032_1_1918 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 ec57982_10032_1_323) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2578 C m ec57982_10032_1_323 (ec57982_10032_1_1918 m) (ec57982_10032_1_2241 C m) (ec57982_10032_1_2786 C m)

private theorem ec57982_10032_1_2797 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_653 (ec57982_10032_1_2541 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2663 C m ec57982_10032_1_653 (ec57982_10032_1_2189 C m) (ec57982_10032_1_2541 C m) (ec57982_10032_1_2778 C m)

private theorem ec57982_10032_1_2798 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) ec57982_10032_1_388 (ec57982_10032_1_2369 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2558 C m ec57982_10032_1_388 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2369 C m) (ec57982_10032_1_2783 C m)

private theorem ec57982_10032_1_2799 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_332 (ec57982_10032_1_2379 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2561 C m ec57982_10032_1_332 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2379 C m) (ec57982_10032_1_2784 C m)

private theorem ec57982_10032_1_2801 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_1038 (ec57982_10032_1_2693 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_1038 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2693 C m) (ec57982_10032_1_2767 C m)

private theorem ec57982_10032_1_2802 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.mul (Nat.succ (nat_lit 9223372036854775807929)) ec57982_10032_1_796) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2472 C m ec57982_10032_1_796 Bool.true (nat_lit 9223372036854775807929) (ec57982_10032_1_2468 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_760 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2465 C m)) (ec57982_10032_1_2789 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec57982_10032_1_2803 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_194 (ec57982_10032_1_2050 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2565 C m ec57982_10032_1_194 (ec57982_10032_1_1995 m) (ec57982_10032_1_2050 C m) (ec57982_10032_1_2795 C m)

private theorem ec57982_10032_1_2805 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) ec57982_10032_1_236 (ec57982_10032_1_2321 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2558 C m ec57982_10032_1_236 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2321 C m) (ec57982_10032_1_2798 C m)

private theorem ec57982_10032_1_2806 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_203 (ec57982_10032_1_2319 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2561 C m ec57982_10032_1_203 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2319 C m) (ec57982_10032_1_2799 C m)

private theorem ec57982_10032_1_2808 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_958 (ec57982_10032_1_2611 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_958 (ec57982_10032_1_143 C) (ec57982_10032_1_2611 C m) (ec57982_10032_1_2788 C m)

private theorem ec57982_10032_1_2810 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_135 ec57982_10032_1_1188 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2565 C m ec57982_10032_1_135 (ec57982_10032_1_1957 C m) ec57982_10032_1_1188 (ec57982_10032_1_2803 C m)

private theorem ec57982_10032_1_2812 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_620 (ec57982_10032_1_2470 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2663 C m ec57982_10032_1_620 (ec57982_10032_1_2212 C m) (ec57982_10032_1_2470 C m) (ec57982_10032_1_2797 C m)

private theorem ec57982_10032_1_2813 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_247 (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2002 m (ec57982_10032_1_2203 m (ec57982_10032_1_1996 m (ec57982_10032_1_2411 C threshold m genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m) (Nat.add ec57982_10032_1_1365 ec57982_10032_1_1335) ec57982_10032_1_1052 (ec57982_10032_1_2004 m) (Nat.add ec57982_10032_1_608 ec57982_10032_1_716) (ec57982_10032_1_418 ec57982_10032_1_231) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2124 m) ec57982_10032_1_274 ec57982_10032_1_812 ec57982_10032_1_608 ec57982_10032_1_716 (ec57982_10032_1_2139 m ec57982_10032_1_4 ec57982_10032_1_274 ec57982_10032_1_511 (ec57982_10032_1_2452 m)) (ec57982_10032_1_2156 m ec57982_10032_1_802 ec57982_10032_1_655 (nat_lit 64) (ec57982_10032_1_2139 m ec57982_10032_1_115 ec57982_10032_1_802 ec57982_10032_1_862 (ec57982_10032_1_2357 m)))) (ec57982_10032_1_2121 m ec57982_10032_1_231 (ec57982_10032_1_2004 m) ec57982_10032_1_1357 (ec57982_10032_1_2122 m)) (nat_lit 9) (@Eq.refl Bool Bool.true) (ec57982_10032_1_2154 m ec57982_10032_1_1365 ec57982_10032_1_1335 Bool.true Bool.true (ec57982_10032_1_2154 m ec57982_10032_1_734 ec57982_10032_1_1110 Bool.false Bool.true (ec57982_10032_1_2159 m ec57982_10032_1_656 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2124 m) ec57982_10032_1_274 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_558 (nat_lit 0) (ec57982_10032_1_2121 m ec57982_10032_1_4 ec57982_10032_1_274 ec57982_10032_1_511 (ec57982_10032_1_2452 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_2124 m)) ec57982_10032_1_539)) (ec57982_10032_1_2159 m ec57982_10032_1_1028 Bool.true (nat_lit 63) (ec57982_10032_1_2158 m ec57982_10032_1_828 ec57982_10032_1_284 ec57982_10032_1_718 ec57982_10032_1_612 (ec57982_10032_1_2162 m ec57982_10032_1_802 ec57982_10032_1_677 (nat_lit 10) (ec57982_10032_1_2121 m ec57982_10032_1_115 ec57982_10032_1_802 ec57982_10032_1_862 (ec57982_10032_1_2357 m))) (ec57982_10032_1_2156 m ec57982_10032_1_151 ec57982_10032_1_474 (nat_lit 7) (ec57982_10032_1_2548 m)) ec57982_10032_1_1866))) (ec57982_10032_1_2154 m ec57982_10032_1_1115 ec57982_10032_1_684 Bool.true Bool.true (ec57982_10032_1_2159 m ec57982_10032_1_1041 Bool.true (nat_lit 9) (ec57982_10032_1_2158 m ec57982_10032_1_260 (ec57982_10032_1_2004 m) ec57982_10032_1_574 ec57982_10032_1_728 (ec57982_10032_1_2162 m ec57982_10032_1_151 ec57982_10032_1_496 (nat_lit 9609216) (ec57982_10032_1_2121 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 384371280)) (ec57982_10032_1_2514 m))) (ec57982_10032_1_2139 m ec57982_10032_1_231 (ec57982_10032_1_2004 m) ec57982_10032_1_1357 (ec57982_10032_1_2122 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec57982_10032_1_260 (ec57982_10032_1_859 C) (ec57982_10032_1_2004 m) (ec57982_10032_1_1880 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec57982_10032_1_859 C) (ec57982_10032_1_2004 m) (ec57982_10032_1_923 C (nat_lit 0) (ec57982_10032_1_2004 m) (ec57982_10032_1_919 C (nat_lit 0) (ec57982_10032_1_1918 m) (ec57982_10032_1_2304 C threshold m genericMarker))))))) (ec57982_10032_1_2159 m ec57982_10032_1_585 Bool.true (nat_lit 96091711) (ec57982_10032_1_2158 m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_474 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2124 m)) (ec57982_10032_1_2548 m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec57982_10032_1_2814 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_128 (ec57982_10032_1_2224 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2561 C m ec57982_10032_1_128 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2224 C m) (ec57982_10032_1_2806 C m)

private theorem ec57982_10032_1_2815 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) ec57982_10032_1_116 (ec57982_10032_1_2218 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2558 C m ec57982_10032_1_116 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2218 C m) (ec57982_10032_1_2805 C m)

private theorem ec57982_10032_1_2816 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_1 ec57982_10032_1_426 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2565 C m ec57982_10032_1_1 ec57982_10032_1_802 ec57982_10032_1_426 (ec57982_10032_1_2810 C m)

private theorem ec57982_10032_1_2817 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) ec57982_10032_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 ec57982_10032_1_1) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2578 C m ec57982_10032_1_1 ec57982_10032_1_802 ec57982_10032_1_426 (ec57982_10032_1_2810 C m)

private theorem ec57982_10032_1_2818 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.mul (Nat.succ (nat_lit 99)) ec57982_10032_1_1455) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2472 C m ec57982_10032_1_1455 Bool.false (nat_lit 99) (ec57982_10032_1_2469 C m (ec57982_10032_1_1988 m) (ec57982_10032_1_1995 m) ec57982_10032_1_1049 ec57982_10032_1_950 (ec57982_10032_1_2471 C m (ec57982_10032_1_1918 m) ec57982_10032_1_973 (nat_lit 5) (ec57982_10032_1_2466 C m ec57982_10032_1_448 (ec57982_10032_1_1918 m) (ec57982_10032_1_2320 C m) (ec57982_10032_1_2734 C m))) (ec57982_10032_1_2464 C m ec57982_10032_1_318 (ec57982_10032_1_1995 m) (ec57982_10032_1_2231 C m) (ec57982_10032_1_2747 C m)) (ec57982_10032_1_2621 m))

private theorem ec57982_10032_1_2821 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 ec57982_10032_1_27) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2559 C m ec57982_10032_1_27 ec57982_10032_1_151 (ec57982_10032_1_2155 C m) (ec57982_10032_1_2814 C m)

private theorem ec57982_10032_1_2822 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_27 (ec57982_10032_1_2155 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2561 C m ec57982_10032_1_27 ec57982_10032_1_151 (ec57982_10032_1_2155 C m) (ec57982_10032_1_2814 C m)

private theorem ec57982_10032_1_2823 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_749 ec57982_10032_1_14) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2555 C m ec57982_10032_1_14 ec57982_10032_1_151 (ec57982_10032_1_2163 C m) (ec57982_10032_1_2815 C m)

private theorem ec57982_10032_1_2824 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) ec57982_10032_1_14 (ec57982_10032_1_2163 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2558 C m ec57982_10032_1_14 ec57982_10032_1_151 (ec57982_10032_1_2163 C m) (ec57982_10032_1_2815 C m)

private theorem ec57982_10032_1_2825 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_976 (ec57982_10032_1_2675 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_976 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2675 C m) (ec57982_10032_1_2801 C m)

private theorem ec57982_10032_1_2826 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2578 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22136092888451461957200)) (ec57982_10032_1_2816 C m)

private theorem ec57982_10032_1_2827 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_473 (ec57982_10032_1_2450 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2663 C m ec57982_10032_1_473 (ec57982_10032_1_1918 m) (ec57982_10032_1_2450 C m) (ec57982_10032_1_2812 C m)

private theorem ec57982_10032_1_2828 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_883 (ec57982_10032_1_2606 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_883 ec57982_10032_1_76 (ec57982_10032_1_2606 C m) (ec57982_10032_1_2808 C m)

private theorem ec57982_10032_1_2829 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.mul (Nat.succ (nat_lit 99)) ec57982_10032_1_1326) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2472 C m ec57982_10032_1_1326 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_2465 C m) (ec57982_10032_1_1975 C m) (ec57982_10032_1_1957 C m) ec57982_10032_1_837 ec57982_10032_1_875 (ec57982_10032_1_2466 C m ec57982_10032_1_102 (ec57982_10032_1_1975 C m) ec57982_10032_1_1182 (ec57982_10032_1_2766 C m)) (ec57982_10032_1_2464 C m ec57982_10032_1_211 (ec57982_10032_1_1957 C m) (ec57982_10032_1_2046 C m) (ec57982_10032_1_2760 C m)) (ec57982_10032_1_1980 C m))

private theorem ec57982_10032_1_2832 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2465 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1975 C m) ec57982_10032_1_820) (Nat.add ec57982_10032_1_822 ec57982_10032_1_829) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2465 C m) (ec57982_10032_1_1975 C m) ec57982_10032_1_820 ec57982_10032_1_822 ec57982_10032_1_829 (ec57982_10032_1_2464 C m ec57982_10032_1_102 (ec57982_10032_1_1975 C m) ec57982_10032_1_1182 (ec57982_10032_1_2766 C m)) (ec57982_10032_1_2474 C m ec57982_10032_1_802 ec57982_10032_1_801 (nat_lit 1) (ec57982_10032_1_2464 C m ec57982_10032_1_9 ec57982_10032_1_802 ec57982_10032_1_485 (ec57982_10032_1_2776 C m)))

private theorem ec57982_10032_1_2833 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (ec57982_10032_1_2173 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 ec57982_10032_1_361) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2660 C m ec57982_10032_1_361 (ec57982_10032_1_2173 C m) (ec57982_10032_1_2332 C m) (ec57982_10032_1_2827 C m)

private theorem ec57982_10032_1_2834 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_361 (ec57982_10032_1_2332 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2663 C m ec57982_10032_1_361 (ec57982_10032_1_2173 C m) (ec57982_10032_1_2332 C m) (ec57982_10032_1_2827 C m)

private theorem ec57982_10032_1_2835 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_849 (ec57982_10032_1_2603 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_849 ec57982_10032_1_72 (ec57982_10032_1_2603 C m) (ec57982_10032_1_2828 C m)

private theorem ec57982_10032_1_2839 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_932 (ec57982_10032_1_2654 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_932 (ec57982_10032_1_2182 C m) (ec57982_10032_1_2654 C m) (ec57982_10032_1_2825 C m)

private theorem ec57982_10032_1_2841 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_177 (ec57982_10032_1_2040 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2663 C m ec57982_10032_1_177 (ec57982_10032_1_2267 C m) (ec57982_10032_1_2040 C m) (ec57982_10032_1_2834 C m)

private theorem ec57982_10032_1_2842 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.add ec57982_10032_1_826 ec57982_10032_1_807) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2468 C m ec57982_10032_1_838 ec57982_10032_1_275 ec57982_10032_1_826 ec57982_10032_1_807 (ec57982_10032_1_2471 C m ec57982_10032_1_802 ec57982_10032_1_794 (nat_lit 100) (ec57982_10032_1_2466 C m ec57982_10032_1_9 ec57982_10032_1_802 ec57982_10032_1_485 (ec57982_10032_1_2776 C m))) (ec57982_10032_1_2474 C m ec57982_10032_1_151 ec57982_10032_1_760 (nat_lit 70) (ec57982_10032_1_2789 C m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec57982_10032_1_2844 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.mul (Nat.succ (nat_lit 99)) ec57982_10032_1_1612) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2472 C m ec57982_10032_1_1612 Bool.false (nat_lit 99) (ec57982_10032_1_2469 C m (ec57982_10032_1_2161 C m) (ec57982_10032_1_1973 C m) ec57982_10032_1_1366 ec57982_10032_1_1088 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2465 C m) (ec57982_10032_1_1957 C m) (ec57982_10032_1_1995 m) ec57982_10032_1_878 ec57982_10032_1_936 (ec57982_10032_1_2466 C m ec57982_10032_1_211 (ec57982_10032_1_1957 C m) (ec57982_10032_1_2046 C m) (ec57982_10032_1_2760 C m)) (ec57982_10032_1_2466 C m ec57982_10032_1_318 (ec57982_10032_1_1995 m) (ec57982_10032_1_2231 C m) (ec57982_10032_1_2747 C m))) (ec57982_10032_1_2464 C m ec57982_10032_1_666 (ec57982_10032_1_1973 C m) (ec57982_10032_1_2425 C m) (ec57982_10032_1_2462 C m)) (ec57982_10032_1_2741 C m))

private theorem ec57982_10032_1_2846 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_93 ec57982_10032_1_1191 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2663 C m ec57982_10032_1_93 (ec57982_10032_1_1915 C m) ec57982_10032_1_1191 (ec57982_10032_1_2841 C m)

private theorem ec57982_10032_1_2847 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (ec57982_10032_1_1915 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 ec57982_10032_1_93) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2660 C m ec57982_10032_1_93 (ec57982_10032_1_1915 C m) ec57982_10032_1_1191 (ec57982_10032_1_2841 C m)

private theorem ec57982_10032_1_2848 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_799 (ec57982_10032_1_2598 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_799 ec57982_10032_1_73 (ec57982_10032_1_2598 C m) (ec57982_10032_1_2835 C m)

private theorem ec57982_10032_1_2850 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_896 (ec57982_10032_1_2620 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_896 (ec57982_10032_1_1943 C m) (ec57982_10032_1_2620 C m) (ec57982_10032_1_2839 C m)

private theorem ec57982_10032_1_2852 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_32 ec57982_10032_1_428 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2663 C m ec57982_10032_1_32 ec57982_10032_1_802 ec57982_10032_1_428 (ec57982_10032_1_2846 C m)

private theorem ec57982_10032_1_2856 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_789 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2664 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3087112972967917062927858926368)) (ec57982_10032_1_2852 C m)

private theorem ec57982_10032_1_2857 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2660 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3087112972967917062927858926368)) (ec57982_10032_1_2852 C m)

private theorem ec57982_10032_1_2858 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_764 (ec57982_10032_1_2592 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_764 ec57982_10032_1_75 (ec57982_10032_1_2592 C m) (ec57982_10032_1_2848 C m)

private theorem ec57982_10032_1_2861 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_851 (ec57982_10032_1_2607 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_851 (ec57982_10032_1_1929 m) (ec57982_10032_1_2607 C m) (ec57982_10032_1_2850 C m)

private theorem ec57982_10032_1_2864 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_712 (ec57982_10032_1_2542 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_712 (ec57982_10032_1_1973 C m) (ec57982_10032_1_2542 C m) (ec57982_10032_1_2858 C m)

private theorem ec57982_10032_1_2869 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.mul (Nat.succ (nat_lit 499)) ec57982_10032_1_1349) Bool.true :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2472 C m ec57982_10032_1_1349 Bool.true (nat_lit 499) (ec57982_10032_1_2468 C m ec57982_10032_1_247 (ec57982_10032_1_1918 m) ec57982_10032_1_805 ec57982_10032_1_980 (ec57982_10032_1_2471 C m ec57982_10032_1_151 ec57982_10032_1_740 (nat_lit 18446744073709551616) (ec57982_10032_1_2466 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419103236400)) (ec57982_10032_1_2780 C m))) (ec57982_10032_1_2464 C m ec57982_10032_1_448 (ec57982_10032_1_1918 m) (ec57982_10032_1_2320 C m) (ec57982_10032_1_2734 C m)) (ec57982_10032_1_2813 C threshold m genericMarker))

private theorem ec57982_10032_1_2871 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_782 (ec57982_10032_1_2596 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_782 (ec57982_10032_1_1970 m) (ec57982_10032_1_2596 C m) (ec57982_10032_1_2861 C m)

private theorem ec57982_10032_1_2872 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_638 (ec57982_10032_1_2515 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_638 (ec57982_10032_1_1993 C m) (ec57982_10032_1_2515 C m) (ec57982_10032_1_2864 C m)

private theorem ec57982_10032_1_2877 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_751 (ec57982_10032_1_2523 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_751 (ec57982_10032_1_2185 C m) (ec57982_10032_1_2523 C m) (ec57982_10032_1_2871 C m)

private theorem ec57982_10032_1_2878 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) (ec57982_10032_1_1918 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1100 ec57982_10032_1_611) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2679 C m ec57982_10032_1_611 (ec57982_10032_1_1918 m) (ec57982_10032_1_2480 C m) (ec57982_10032_1_2872 C m)

private theorem ec57982_10032_1_2879 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_611 (ec57982_10032_1_2480 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_611 (ec57982_10032_1_1918 m) (ec57982_10032_1_2480 C m) (ec57982_10032_1_2872 C m)

private theorem ec57982_10032_1_2880 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_537 (ec57982_10032_1_2392 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_537 (ec57982_10032_1_2225 C m) (ec57982_10032_1_2392 C m) (ec57982_10032_1_2879 C m)

private theorem ec57982_10032_1_2881 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_702 (ec57982_10032_1_2495 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_702 (ec57982_10032_1_1935 C m) (ec57982_10032_1_2495 C m) (ec57982_10032_1_2877 C m)

private theorem ec57982_10032_1_2882 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)) (ec57982_10032_1_1935 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1148 ec57982_10032_1_702) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2707 C m ec57982_10032_1_702 (ec57982_10032_1_1935 C m) (ec57982_10032_1_2495 C m) (ec57982_10032_1_2877 C m)

private theorem ec57982_10032_1_2883 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_383 (ec57982_10032_1_2178 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_383 (ec57982_10032_1_2293 C m) (ec57982_10032_1_2178 C m) (ec57982_10032_1_2880 C m)

private theorem ec57982_10032_1_2884 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_675 (ec57982_10032_1_2405 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_675 (ec57982_10032_1_2239 C m) (ec57982_10032_1_2405 m) (ec57982_10032_1_2881 C m)

private theorem ec57982_10032_1_2885 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_222 (ec57982_10032_1_2061 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_222 (ec57982_10032_1_859 C) (ec57982_10032_1_2061 C m) (ec57982_10032_1_2883 C m)

private theorem ec57982_10032_1_2886 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_605 (ec57982_10032_1_2328 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_605 (ec57982_10032_1_2006 m) (ec57982_10032_1_2328 m) (ec57982_10032_1_2884 C m)

private theorem ec57982_10032_1_2887 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_95 ec57982_10032_1_1190 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_95 (ec57982_10032_1_2000 C m) ec57982_10032_1_1190 (ec57982_10032_1_2885 C m)

private theorem ec57982_10032_1_2888 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_52 ec57982_10032_1_422 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2681 C m ec57982_10032_1_52 ec57982_10032_1_802 ec57982_10032_1_422 (ec57982_10032_1_2887 C m)

private theorem ec57982_10032_1_2889 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) ec57982_10032_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1100 ec57982_10032_1_52) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2679 C m ec57982_10032_1_52 ec57982_10032_1_802 ec57982_10032_1_422 (ec57982_10032_1_2887 C m)

private theorem ec57982_10032_1_2890 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_509 (ec57982_10032_1_2301 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_509 (ec57982_10032_1_1936 m) (ec57982_10032_1_2301 m) (ec57982_10032_1_2886 C m)

private theorem ec57982_10032_1_2891 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1100 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2679 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25725935907376086734344847660)) (ec57982_10032_1_2888 C m)

private theorem ec57982_10032_1_2892 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2148 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_358 (ec57982_10032_1_2340 C m) (ec57982_10032_1_687 ec57982_10032_1_1294) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2148 C m) (nat_lit 0) ec57982_10032_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_2348 C m)) (ec57982_10032_1_2350 C m ec57982_10032_1_19 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2098 C m) (ec57982_10032_1_2614 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec57982_10032_1_2354 C m ec57982_10032_1_651 ec57982_10032_1_1294 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2348 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1941 m) (nat_lit 0) ec57982_10032_1_577 (ec57982_10032_1_2365 C m) (ec57982_10032_1_2346 C m ec57982_10032_1_110 (ec57982_10032_1_1941 m) (ec57982_10032_1_2315 C m) (ec57982_10032_1_2344 C m)) (ec57982_10032_1_2543 m (ec57982_10032_1_2219 m (ec57982_10032_1_2207 m (ec57982_10032_1_2600 m (ec57982_10032_1_2330 C threshold m genericMarker))) (ec57982_10032_1_2697 m)))) (ec57982_10032_1_2354 C m ec57982_10032_1_471 ec57982_10032_1_1118 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2348 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2052 C m) (nat_lit 0) ec57982_10032_1_338 (ec57982_10032_1_2365 C m) (ec57982_10032_1_2346 C m (nat_lit 1) (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_2701 C m)) (ec57982_10032_1_2068 C m (ec57982_10032_1_205 (ec57982_10032_1_2262 C m) (Nat.add ec57982_10032_1_634 ec57982_10032_1_741) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2052 C m) (nat_lit 0) ec57982_10032_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_2273 C m)) (ec57982_10032_1_2284 C m (nat_lit 1) (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 244)) (ec57982_10032_1_2511 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2273 C m) ec57982_10032_1_634 ec57982_10032_1_741 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2273 C m) ec57982_10032_1_538 Bool.true (nat_lit 59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2273 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2026 C m) (nat_lit 0) ec57982_10032_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2273 C m)) (ec57982_10032_1_2281 C m ec57982_10032_1_23 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2109 C m) (ec57982_10032_1_2275 C m)) (ec57982_10032_1_2725 C m (ec57982_10032_1_2314 C m (ec57982_10032_1_2657 C m (ec57982_10032_1_2330 C threshold m genericMarker)) (ec57982_10032_1_2312 C m (ec57982_10032_1_2698 C m (ec57982_10032_1_2104 C m (ec57982_10032_1_2431 C threshold m genericMarker) (ec57982_10032_1_2215 C m))) (ec57982_10032_1_2751 C m (ec57982_10032_1_2526 C threshold m genericMarker))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2273 C m) (ec57982_10032_1_2044 C m) (ec57982_10032_1_2052 C m) ec57982_10032_1_518 ec57982_10032_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2273 C m) (ec57982_10032_1_2026 C m) ec57982_10032_1_382 (nat_lit 60) (ec57982_10032_1_2284 C m ec57982_10032_1_23 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2109 C m) (ec57982_10032_1_2275 C m))) (ec57982_10032_1_2281 C m (nat_lit 1) (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 244)) (ec57982_10032_1_2511 C m)) (ec57982_10032_1_2119 C m)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2348 C m) (ec57982_10032_1_2204 C m) (ec57982_10032_1_2148 C m) ec57982_10032_1_823 ec57982_10032_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2348 C m) (ec57982_10032_1_1941 m) (ec57982_10032_1_2052 C m) ec57982_10032_1_583 ec57982_10032_1_362 (ec57982_10032_1_2350 C m ec57982_10032_1_110 (ec57982_10032_1_1941 m) (ec57982_10032_1_2315 C m) (ec57982_10032_1_2344 C m)) (ec57982_10032_1_2350 C m (nat_lit 1) (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_2701 C m))) (ec57982_10032_1_2346 C m ec57982_10032_1_19 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2098 C m) (ec57982_10032_1_2614 C m)) (ec57982_10032_1_2677 C threshold m genericMarker))))

private theorem ec57982_10032_1_2893 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_324 (ec57982_10032_1_2220 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_324 (ec57982_10032_1_1892 m) (ec57982_10032_1_2220 m) (ec57982_10032_1_2890 C m)

private theorem ec57982_10032_1_2894 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_179 (ec57982_10032_1_2157 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_179 ec57982_10032_1_1012 (ec57982_10032_1_2157 m) (ec57982_10032_1_2893 C m)

private theorem ec57982_10032_1_2895 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_96 (ec57982_10032_1_2060 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_96 ec57982_10032_1_756 (ec57982_10032_1_2060 m) (ec57982_10032_1_2894 C m)

private theorem ec57982_10032_1_2896 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) ec57982_10032_1_60 ec57982_10032_1_454 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2704 C m ec57982_10032_1_60 (ec57982_10032_1_1998 m) ec57982_10032_1_454 (ec57982_10032_1_2895 C m)

private theorem ec57982_10032_1_2897 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1148 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2707 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3242593793306788828)) (ec57982_10032_1_2896 C m)

private theorem ec57982_10032_1_2898 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_151) (Nat.mul (nat_lit 1048576) ec57982_10032_1_1162) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2705 C m) ec57982_10032_1_151 ec57982_10032_1_1162 (nat_lit 1048576) (ec57982_10032_1_2897 C m)

private theorem ec57982_10032_1_2899 :
    ∀ (C m : Nat), @Eq Real ec57982_10032_1_756 ec57982_10032_1_289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1206 ec57982_10032_1_1246) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2717 C m ec57982_10032_1_289 ec57982_10032_1_756 ec57982_10032_1_1206 ec57982_10032_1_1246 (ec57982_10032_1_2715 C m ec57982_10032_1_151 ec57982_10032_1_1163 (nat_lit 2) (ec57982_10032_1_2706 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3242593793306788828)) (ec57982_10032_1_2896 C m))) (ec57982_10032_1_2707 C m ec57982_10032_1_96 ec57982_10032_1_756 (ec57982_10032_1_2060 m) (ec57982_10032_1_2894 C m))

private theorem ec57982_10032_1_2900 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1206 ec57982_10032_1_1246) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2899 C m ec57982_10032_1_1045

private theorem ec57982_10032_1_2901 :
    ∀ (C m : Nat), @Eq Real (ec57982_10032_1_2239 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1935 C m) (ec57982_10032_1_2185 C m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1340 ec57982_10032_1_1683) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2712 C m (ec57982_10032_1_2239 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1935 C m) (ec57982_10032_1_2185 C m)) ec57982_10032_1_1340 ec57982_10032_1_1683 (ec57982_10032_1_2706 C m ec57982_10032_1_675 (ec57982_10032_1_2239 C m) (ec57982_10032_1_2405 m) (ec57982_10032_1_2881 C m)) (ec57982_10032_1_2718 C m (ec57982_10032_1_1935 C m) (ec57982_10032_1_2185 C m) ec57982_10032_1_1368 ec57982_10032_1_1398 (ec57982_10032_1_2882 C m) (ec57982_10032_1_2707 C m ec57982_10032_1_751 (ec57982_10032_1_2185 C m) (ec57982_10032_1_2523 C m) (ec57982_10032_1_2871 C m)))

private theorem ec57982_10032_1_2904 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.mul (Nat.succ (nat_lit 270215977642229759)) ec57982_10032_1_1587) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2710 C m ec57982_10032_1_1587 Bool.false (nat_lit 270215977642229759) (ec57982_10032_1_2900 C m)

private theorem ec57982_10032_1_2906 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1279 ec57982_10032_1_1698) Bool.false :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2685 C m (ec57982_10032_1_2225 C m) (ec57982_10032_1_2222 C m ec57982_10032_1_75) ec57982_10032_1_1279 ec57982_10032_1_1698 (ec57982_10032_1_2683 C m ec57982_10032_1_537 (ec57982_10032_1_2225 C m) (ec57982_10032_1_2392 C m) (ec57982_10032_1_2879 C m)) (ec57982_10032_1_2687 C m (ec57982_10032_1_2212 C m) ec57982_10032_1_75 ec57982_10032_1_1488 ec57982_10032_1_1378 (ec57982_10032_1_2679 C m ec57982_10032_1_994 (ec57982_10032_1_2212 C m) (ec57982_10032_1_2619 C m) (ec57982_10032_1_2758 C m)) (ec57982_10032_1_2679 C m ec57982_10032_1_764 ec57982_10032_1_75 (ec57982_10032_1_2592 C m) (ec57982_10032_1_2848 C m))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec57982_10032_1_2198 C m) (ec57982_10032_1_2173 C m) Bool.false (nat_lit 10000) (nat_lit 1) (ec57982_10032_1_2264 C m) (@Eq.refl Bool Bool.true)).1 ((ec57982_10032_1_2238 C m).1 (ec57982_10032_1_2892 C threshold m genericMarker)))

private theorem ec57982_10032_1_2907 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1701 ec57982_10032_1_1702) (Bool.or Bool.false Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2709 C m ec57982_10032_1_1701 ec57982_10032_1_1702 Bool.false Bool.false (ec57982_10032_1_2710 C m ec57982_10032_1_1695 Bool.false (nat_lit 58) (ec57982_10032_1_2717 C m (ec57982_10032_1_1943 C m) (ec57982_10032_1_1935 C m) ec57982_10032_1_1480 ec57982_10032_1_1368 (ec57982_10032_1_2706 C m ec57982_10032_1_896 (ec57982_10032_1_1943 C m) (ec57982_10032_1_2620 C m) (ec57982_10032_1_2839 C m)) (ec57982_10032_1_2882 C m) (ec57982_10032_1_1953 C m))) (ec57982_10032_1_2712 C m (ec57982_10032_1_2185 C m) (ec57982_10032_1_2182 C m) ec57982_10032_1_1391 ec57982_10032_1_1492 (ec57982_10032_1_2706 C m ec57982_10032_1_751 (ec57982_10032_1_2185 C m) (ec57982_10032_1_2523 C m) (ec57982_10032_1_2871 C m)) (ec57982_10032_1_2707 C m ec57982_10032_1_932 (ec57982_10032_1_2182 C m) (ec57982_10032_1_2654 C m) (ec57982_10032_1_2825 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec57982_10032_1_2167 C m) (ec57982_10032_1_2128 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec57982_10032_1_2167 C m) (ec57982_10032_1_2128 C m) Bool.false (nat_lit 1) (nat_lit 0) (ec57982_10032_1_192 (ec57982_10032_1_2128 C m) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one))))

private theorem ec57982_10032_1_2908 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.mul (Nat.succ (nat_lit 39321599)) ec57982_10032_1_1769) Bool.false :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2688 C m ec57982_10032_1_1769 Bool.false (nat_lit 39321599) (ec57982_10032_1_2906 C threshold m genericMarker)

private theorem ec57982_10032_1_2909 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.add ec57982_10032_1_1734 ec57982_10032_1_1819) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2473 C m ec57982_10032_1_1734 ec57982_10032_1_1819 Bool.true Bool.true (ec57982_10032_1_2476 C m ec57982_10032_1_1637 Bool.true Bool.true (ec57982_10032_1_2842 C m) (ec57982_10032_1_2473 C m ec57982_10032_1_865 ec57982_10032_1_1515 Bool.true Bool.false (ec57982_10032_1_2802 C m) (ec57982_10032_1_2775 C m))) (ec57982_10032_1_2473 C m ec57982_10032_1_1740 ec57982_10032_1_1697 Bool.false Bool.true (ec57982_10032_1_2473 C m ec57982_10032_1_1354 ec57982_10032_1_1631 Bool.false Bool.false (ec57982_10032_1_2829 C m) (ec57982_10032_1_2844 C m)) (ec57982_10032_1_2473 C m ec57982_10032_1_1486 ec57982_10032_1_1383 Bool.false Bool.true (ec57982_10032_1_2818 C m) (ec57982_10032_1_2869 C threshold m genericMarker)))

private theorem ec57982_10032_1_2912 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (ec57982_10032_1_2293 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_2225 C m) ec57982_10032_1_820) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1249 ec57982_10032_1_1609) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2690 C m (ec57982_10032_1_2293 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_2225 C m) ec57982_10032_1_820) ec57982_10032_1_1249 ec57982_10032_1_1609 (ec57982_10032_1_2683 C m ec57982_10032_1_383 (ec57982_10032_1_2293 C m) (ec57982_10032_1_2178 C m) (ec57982_10032_1_2880 C m)) (ec57982_10032_1_2687 C m (ec57982_10032_1_2225 C m) ec57982_10032_1_820 ec57982_10032_1_1272 ec57982_10032_1_1205 (ec57982_10032_1_2679 C m ec57982_10032_1_537 (ec57982_10032_1_2225 C m) (ec57982_10032_1_2392 C m) (ec57982_10032_1_2879 C m)) (ec57982_10032_1_2694 C m (nat_lit 1) (ec57982_10032_1_2889 C m)))

private theorem ec57982_10032_1_2914 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1636 ec57982_10032_1_1225) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2689 C m ec57982_10032_1_1636 ec57982_10032_1_1225 Bool.true Bool.true (ec57982_10032_1_2688 C m ec57982_10032_1_1628 Bool.true (nat_lit 74) (ec57982_10032_1_2691 C m (ec57982_10032_1_859 C) (ec57982_10032_1_1918 m) ec57982_10032_1_1234 ec57982_10032_1_1292 (ec57982_10032_1_2683 C m ec57982_10032_1_222 (ec57982_10032_1_859 C) (ec57982_10032_1_2061 C m) (ec57982_10032_1_2883 C m)) (ec57982_10032_1_2878 C m) (ec57982_10032_1_2335 C threshold m genericMarker))) (ec57982_10032_1_2688 C m ec57982_10032_1_1179 Bool.true (nat_lit 6431483976844021680441610239) (ec57982_10032_1_2691 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_1127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2682 C m)) (ec57982_10032_1_2891 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec57982_10032_1_2915 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) ec57982_10032_1_1786 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1726 ec57982_10032_1_1786) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2689 C m ec57982_10032_1_1726 ec57982_10032_1_1786 Bool.true Bool.true (ec57982_10032_1_2914 C threshold m genericMarker)

private theorem ec57982_10032_1_2971 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1666 ec57982_10032_1_1662) (Bool.or Bool.false Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2689 C m ec57982_10032_1_1666 ec57982_10032_1_1662 Bool.false Bool.false (ec57982_10032_1_2688 C m ec57982_10032_1_1656 Bool.false (nat_lit 614399) (ec57982_10032_1_2690 C m ec57982_10032_1_161 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec57982_10032_1_802) ec57982_10032_1_1416 ec57982_10032_1_1208 (ec57982_10032_1_2684 C m ec57982_10032_1_73 ec57982_10032_1_1389 (nat_lit 256) (ec57982_10032_1_2683 C m ec57982_10032_1_799 ec57982_10032_1_73 (ec57982_10032_1_2598 C m) (ec57982_10032_1_2835 C m))) (ec57982_10032_1_2694 C m (nat_lit 595) (ec57982_10032_1_2889 C m)) ec57982_10032_1_549.2)) (ec57982_10032_1_2688 C m ec57982_10032_1_1647 Bool.false (nat_lit 157286399) (ec57982_10032_1_2685 C m ec57982_10032_1_72 ec57982_10032_1_802 ec57982_10032_1_1434 ec57982_10032_1_1186 (ec57982_10032_1_2683 C m ec57982_10032_1_849 ec57982_10032_1_72 (ec57982_10032_1_2603 C m) (ec57982_10032_1_2828 C m)) (ec57982_10032_1_2889 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))

private theorem ec57982_10032_1_2972 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (ec57982_10032_1_2032 C m) (ec57982_10032_1_1993 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) (Nat.add ec57982_10032_1_1734 ec57982_10032_1_1819) (ec57982_10032_1_2032 C m) (ec57982_10032_1_1993 C m) ec57982_10032_1_1296 ec57982_10032_1_1047 (ec57982_10032_1_2832 C m) (ec57982_10032_1_2733 C m) (nat_lit 99) (@Eq.refl Bool Bool.true) (ec57982_10032_1_2909 C threshold m genericMarker)

private theorem ec57982_10032_1_2973 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_1964 C m (ec57982_10032_1_1959 C m) → False :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec57982_10032_1_1964 C m (ec57982_10032_1_1959 C m)) (ec57982_10032_1_1993 C m) (ec57982_10032_1_2032 C m) (ec57982_10032_1_2443 C threshold m genericMarker) (ec57982_10032_1_2972 C threshold m genericMarker)

private theorem ec57982_10032_1_2974 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (ec57982_10032_1_1959 C m) (ec57982_10032_1_1915 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec57982_10032_1_1915 C m) (ec57982_10032_1_1959 C m) (ec57982_10032_1_2973 C threshold m genericMarker)

private theorem ec57982_10032_1_2975 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1657 ec57982_10032_1_1700) (Bool.or Bool.false Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2709 C m ec57982_10032_1_1657 ec57982_10032_1_1700 Bool.false Bool.false (ec57982_10032_1_2717 C m (ec57982_10032_1_1970 m) (ec57982_10032_1_1998 m) ec57982_10032_1_1421 ec57982_10032_1_1220 (ec57982_10032_1_2706 C m ec57982_10032_1_782 (ec57982_10032_1_1970 m) (ec57982_10032_1_2596 C m) (ec57982_10032_1_2861 C m)) (ec57982_10032_1_2707 C m ec57982_10032_1_60 (ec57982_10032_1_1998 m) ec57982_10032_1_454 (ec57982_10032_1_2895 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec57982_10032_1_1932 m) (ec57982_10032_1_1911 m) (ec57982_10032_1_2287 m))) (ec57982_10032_1_2717 C m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_10032_1_1929 m)) (ec57982_10032_1_1970 m) ec57982_10032_1_1447 ec57982_10032_1_1428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec57982_10032_1_2705 C m) (ec57982_10032_1_1929 m) ec57982_10032_1_1447 (ec57982_10032_1_2707 C m ec57982_10032_1_851 (ec57982_10032_1_1929 m) (ec57982_10032_1_2607 C m) (ec57982_10032_1_2850 C m))) (ec57982_10032_1_2707 C m ec57982_10032_1_782 (ec57982_10032_1_1970 m) (ec57982_10032_1_2596 C m) (ec57982_10032_1_2861 C m)) (ec57982_10032_1_1917 m).1)

private theorem ec57982_10032_1_2976 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) ec57982_10032_1_1812 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1801 ec57982_10032_1_1812) (Bool.or Bool.false Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2709 C m ec57982_10032_1_1801 ec57982_10032_1_1812 Bool.false Bool.false (ec57982_10032_1_2975 C m)

private theorem ec57982_10032_1_2977 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (ec57982_10032_1_2038 m) (ec57982_10032_1_2012 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1351 ec57982_10032_1_1615) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2716 C m (ec57982_10032_1_2038 m) (ec57982_10032_1_2012 m) ec57982_10032_1_1351 ec57982_10032_1_1615 (ec57982_10032_1_2715 C m (ec57982_10032_1_2006 m) ec57982_10032_1_1314 (nat_lit 65536) (ec57982_10032_1_2706 C m ec57982_10032_1_605 (ec57982_10032_1_2006 m) (ec57982_10032_1_2328 m) (ec57982_10032_1_2884 C m))) (ec57982_10032_1_2718 C m (ec57982_10032_1_1936 m) ec57982_10032_1_282 ec57982_10032_1_1289 ec57982_10032_1_1203 (ec57982_10032_1_2707 C m ec57982_10032_1_509 (ec57982_10032_1_1936 m) (ec57982_10032_1_2301 m) (ec57982_10032_1_2886 C m)) (ec57982_10032_1_2898 C m))

private theorem ec57982_10032_1_2978 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1351 ec57982_10032_1_1615) Bool.true :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2977 C m (ec57982_10032_1_2023 m (ec57982_10032_1_1994 m (ec57982_10032_1_2009 m (ec57982_10032_1_2003 m (ec57982_10032_1_2244 C threshold m genericMarker)))))

private theorem ec57982_10032_1_2979 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.mul (Nat.succ (nat_lit 3932159)) ec57982_10032_1_1736) Bool.true :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2710 C m ec57982_10032_1_1736 Bool.true (nat_lit 3932159) (ec57982_10032_1_2978 C threshold m genericMarker)

private theorem ec57982_10032_1_2980 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (ec57982_10032_1_2005 m) (ec57982_10032_1_1920 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1313 ec57982_10032_1_1608) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2716 C m (ec57982_10032_1_2005 m) (ec57982_10032_1_1920 m) ec57982_10032_1_1313 ec57982_10032_1_1608 (ec57982_10032_1_2715 C m (ec57982_10032_1_1936 m) ec57982_10032_1_1293 (nat_lit 65536) (ec57982_10032_1_2706 C m ec57982_10032_1_509 (ec57982_10032_1_1936 m) (ec57982_10032_1_2301 m) (ec57982_10032_1_2886 C m))) (ec57982_10032_1_2718 C m (ec57982_10032_1_1892 m) ec57982_10032_1_282 ec57982_10032_1_1269 ec57982_10032_1_1203 (ec57982_10032_1_2707 C m ec57982_10032_1_324 (ec57982_10032_1_1892 m) (ec57982_10032_1_2220 m) (ec57982_10032_1_2890 C m)) (ec57982_10032_1_2898 C m))

private theorem ec57982_10032_1_2981 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2485 C m) (Nat.add ec57982_10032_1_694 ec57982_10032_1_502) Bool.true :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2494 C m (ec57982_10032_1_1959 C m) (ec57982_10032_1_1915 C m) ec57982_10032_1_694 ec57982_10032_1_502 (ec57982_10032_1_2491 C m (ec57982_10032_1_1901 C m) ec57982_10032_1_678 (nat_lit 2) (ec57982_10032_1_2488 C m ec57982_10032_1_100 (ec57982_10032_1_1901 C m) (ec57982_10032_1_2338 C m) (ec57982_10032_1_2719 C m))) (ec57982_10032_1_2482 C m (nat_lit 1) (ec57982_10032_1_1915 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec57982_10032_1_2749 C m)) (ec57982_10032_1_2974 C threshold m genericMarker)

private theorem ec57982_10032_1_2982 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) ec57982_10032_1_1504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1738 ec57982_10032_1_1504) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2709 C m ec57982_10032_1_1738 ec57982_10032_1_1504 Bool.true Bool.false (ec57982_10032_1_2979 C threshold m genericMarker)

private theorem ec57982_10032_1_2983 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1313 ec57982_10032_1_1608) Bool.true :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2980 C m (ec57982_10032_1_1960 m (ec57982_10032_1_2325 C threshold m genericMarker))

private theorem ec57982_10032_1_2984 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.mul (Nat.succ (nat_lit 59)) ec57982_10032_1_1729) Bool.true :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2710 C m ec57982_10032_1_1729 Bool.true (nat_lit 59) (ec57982_10032_1_2983 C threshold m genericMarker)

private theorem ec57982_10032_1_2985 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1585 ec57982_10032_1_1674) (Bool.or Bool.true Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2689 C m ec57982_10032_1_1585 ec57982_10032_1_1674 Bool.true Bool.false (ec57982_10032_1_2688 C m ec57982_10032_1_1571 Bool.true (nat_lit 11126783) (ec57982_10032_1_2691 C m ec57982_10032_1_838 ec57982_10032_1_275 ec57982_10032_1_1207 ec57982_10032_1_1187 (ec57982_10032_1_2684 C m ec57982_10032_1_802 ec57982_10032_1_1178 (nat_lit 100) (ec57982_10032_1_2683 C m ec57982_10032_1_52 ec57982_10032_1_802 ec57982_10032_1_422 (ec57982_10032_1_2887 C m))) (ec57982_10032_1_2686 C m ec57982_10032_1_151 ec57982_10032_1_1127 (nat_lit 70) (ec57982_10032_1_2891 C m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec57982_10032_1_2688 C m ec57982_10032_1_1669 Bool.false (nat_lit 39321599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2682 C m) (ec57982_10032_1_1973 C m) (ec57982_10032_1_1993 C m) ec57982_10032_1_1336 ec57982_10032_1_1322 (ec57982_10032_1_2683 C m ec57982_10032_1_712 (ec57982_10032_1_1973 C m) (ec57982_10032_1_2542 C m) (ec57982_10032_1_2858 C m)) (ec57982_10032_1_2679 C m ec57982_10032_1_638 (ec57982_10032_1_1993 C m) (ec57982_10032_1_2515 C m) (ec57982_10032_1_2864 C m)) (ec57982_10032_1_2015 C m)))

private theorem ec57982_10032_1_2986 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2554 C m) (Nat.add ec57982_10032_1_1720 ec57982_10032_1_1814) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2567 C m ec57982_10032_1_1720 ec57982_10032_1_1814 Bool.true Bool.true (ec57982_10032_1_2567 C m ec57982_10032_1_1655 ec57982_10032_1_1117 Bool.true Bool.false (ec57982_10032_1_2575 C m ec57982_10032_1_1642 Bool.true (nat_lit 31) (ec57982_10032_1_2568 C m (ec57982_10032_1_1987 m) (ec57982_10032_1_1923 m) ec57982_10032_1_1146 ec57982_10032_1_1410 (ec57982_10032_1_2572 C m (ec57982_10032_1_1918 m) ec57982_10032_1_1076 (nat_lit 65536) (ec57982_10032_1_2556 C m ec57982_10032_1_595 (ec57982_10032_1_1918 m) (ec57982_10032_1_2451 C m) (ec57982_10032_1_2756 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2554 C m) (ec57982_10032_1_1893 m) ec57982_10032_1_282 ec57982_10032_1_1031 ec57982_10032_1_911 (ec57982_10032_1_2782 C m) (ec57982_10032_1_2566 C m ec57982_10032_1_151 ec57982_10032_1_817 (nat_lit 1048576) (ec57982_10032_1_2823 C m))) (ec57982_10032_1_2415 C threshold m genericMarker))) (ec57982_10032_1_2575 C m ec57982_10032_1_1050 Bool.false (nat_lit 59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2554 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1924 C m) (nat_lit 0) ec57982_10032_1_987 (ec57982_10032_1_2581 C m) (ec57982_10032_1_2555 C m ec57982_10032_1_388 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2369 C m) (ec57982_10032_1_2783 C m)) (ec57982_10032_1_2431 C threshold m genericMarker)))) (ec57982_10032_1_2567 C m ec57982_10032_1_1619 ec57982_10032_1_1763 Bool.false Bool.true (ec57982_10032_1_2575 C m ec57982_10032_1_1601 Bool.false (nat_lit 59) (ec57982_10032_1_2576 C m (ec57982_10032_1_2041 C m) (ec57982_10032_1_2026 C m) ec57982_10032_1_1453 ec57982_10032_1_867 (ec57982_10032_1_2574 C m (ec57982_10032_1_1893 m) (ec57982_10032_1_1931 C m) ec57982_10032_1_1025 ec57982_10032_1_953 (ec57982_10032_1_2781 C m) (ec57982_10032_1_2556 C m ec57982_10032_1_236 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2321 C m) (ec57982_10032_1_2798 C m))) (ec57982_10032_1_2555 C m ec57982_10032_1_116 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2218 C m) (ec57982_10032_1_2805 C m)) (ec57982_10032_1_2526 C threshold m genericMarker))) (ec57982_10032_1_2567 C m ec57982_10032_1_1646 ec57982_10032_1_1484 Bool.false Bool.true (ec57982_10032_1_2576 C m (ec57982_10032_1_2204 C m) (ec57982_10032_1_2148 C m) ec57982_10032_1_1460 ec57982_10032_1_1121 (ec57982_10032_1_2574 C m (ec57982_10032_1_1941 m) (ec57982_10032_1_2052 C m) ec57982_10032_1_1164 ec57982_10032_1_784 (ec57982_10032_1_2556 C m ec57982_10032_1_725 (ec57982_10032_1_1941 m) (ec57982_10032_1_2532 C m) (ec57982_10032_1_2557 C m)) (ec57982_10032_1_2556 C m (nat_lit 1) (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 154742504910672534370780508)) (ec57982_10032_1_2824 C m))) (ec57982_10032_1_2555 C m ec57982_10032_1_676 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2467 C m) (ec57982_10032_1_2730 C m)) (ec57982_10032_1_2677 C threshold m genericMarker)) (ec57982_10032_1_2575 C m ec57982_10032_1_1451 Bool.true (nat_lit 2097151) (ec57982_10032_1_2568 C m ec57982_10032_1_247 (ec57982_10032_1_1918 m) ec57982_10032_1_869 ec57982_10032_1_1069 (ec57982_10032_1_2572 C m ec57982_10032_1_151 ec57982_10032_1_853 (nat_lit 18446744073709551616) (ec57982_10032_1_2556 C m ec57982_10032_1_14 ec57982_10032_1_151 (ec57982_10032_1_2163 C m) (ec57982_10032_1_2815 C m))) (ec57982_10032_1_2555 C m ec57982_10032_1_595 (ec57982_10032_1_1918 m) (ec57982_10032_1_2451 C m) (ec57982_10032_1_2756 C m)) (ec57982_10032_1_2813 C threshold m genericMarker)))))

private theorem ec57982_10032_1_2988 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2485 C m) (Nat.add ec57982_10032_1_1334 ec57982_10032_1_1000) (Bool.or Bool.false Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2492 C m ec57982_10032_1_1334 ec57982_10032_1_1000 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2485 C m) ec57982_10032_1_1306 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_2485 C m) (ec57982_10032_1_2267 C m) (ec57982_10032_1_2268 C m) ec57982_10032_1_590 ec57982_10032_1_1077 (ec57982_10032_1_2488 C m ec57982_10032_1_35 (ec57982_10032_1_2267 C m) (ec57982_10032_1_2043 C m) (ec57982_10032_1_2737 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2485 C m) (ec57982_10032_1_1901 C m) (ec57982_10032_1_2198 C m) ec57982_10032_1_649 ec57982_10032_1_707 (ec57982_10032_1_2482 C m ec57982_10032_1_100 (ec57982_10032_1_1901 C m) (ec57982_10032_1_2338 C m) (ec57982_10032_1_2719 C m)) (ec57982_10032_1_2482 C m ec57982_10032_1_210 (ec57982_10032_1_2198 C m) (ec57982_10032_1_2391 C m) (ec57982_10032_1_2486 C m))) (ec57982_10032_1_2257 C m))) (ec57982_10032_1_2981 C threshold m genericMarker)

private theorem ec57982_10032_1_3022 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1738 ec57982_10032_1_1504) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2982 C threshold m genericMarker (ec57982_10032_1_2710 C m ec57982_10032_1_1491 Bool.false (nat_lit 58) (ec57982_10032_1_2713 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1943 C m) (nat_lit 0) ec57982_10032_1_1474 (ec57982_10032_1_2711 C m) (ec57982_10032_1_2707 C m ec57982_10032_1_896 (ec57982_10032_1_1943 C m) (ec57982_10032_1_2620 C m) (ec57982_10032_1_2839 C m)) (ec57982_10032_1_2074 C m (ec57982_10032_1_2325 C threshold m genericMarker))))

private theorem ec57982_10032_1_3023 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) ec57982_10032_1_1857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1798 ec57982_10032_1_1857) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2709 C m ec57982_10032_1_1798 ec57982_10032_1_1857 Bool.true Bool.false (ec57982_10032_1_3022 C threshold m genericMarker)

private theorem ec57982_10032_1_3026 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1651 ec57982_10032_1_1600) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2709 C m ec57982_10032_1_1651 ec57982_10032_1_1600 Bool.true Bool.false (ec57982_10032_1_2710 C m ec57982_10032_1_1640 Bool.true (nat_lit 257698037759) (ec57982_10032_1_2716 C m ec57982_10032_1_1012 (ec57982_10032_1_2006 m) ec57982_10032_1_1250 ec57982_10032_1_1312 (ec57982_10032_1_2706 C m ec57982_10032_1_179 ec57982_10032_1_1012 (ec57982_10032_1_2157 m) (ec57982_10032_1_2893 C m)) (ec57982_10032_1_2707 C m ec57982_10032_1_605 (ec57982_10032_1_2006 m) (ec57982_10032_1_2328 m) (ec57982_10032_1_2884 C m)) (ec57982_10032_1_2037 m (ec57982_10032_1_1985 m (ec57982_10032_1_2244 C threshold m genericMarker))))) (ec57982_10032_1_2904 C m)

private theorem ec57982_10032_1_3027 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1832 ec57982_10032_1_1793) (Bool.or Bool.false Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2689 C m ec57982_10032_1_1832 ec57982_10032_1_1793 Bool.false Bool.false (ec57982_10032_1_2689 C m ec57982_10032_1_1727 ec57982_10032_1_1780 Bool.false Bool.false (ec57982_10032_1_2688 C m ec57982_10032_1_1722 Bool.false (nat_lit 39321599) (ec57982_10032_1_2685 C m (ec57982_10032_1_2212 C m) (ec57982_10032_1_2216 C m) ec57982_10032_1_1494 ec57982_10032_1_1506 (ec57982_10032_1_2683 C m ec57982_10032_1_994 (ec57982_10032_1_2212 C m) (ec57982_10032_1_2619 C m) (ec57982_10032_1_2758 C m)) (ec57982_10032_1_2686 C m (ec57982_10032_1_2189 C m) ec57982_10032_1_1503 (nat_lit 2) (ec57982_10032_1_2679 C m ec57982_10032_1_1018 (ec57982_10032_1_2189 C m) (ec57982_10032_1_2668 C m) (ec57982_10032_1_2680 C m))) (ec57982_10032_1_2242 C m))) (ec57982_10032_1_2688 C m ec57982_10032_1_1778 Bool.false (nat_lit 39321599) (ec57982_10032_1_2685 C m ec57982_10032_1_75 ec57982_10032_1_505 ec57982_10032_1_1377 ec57982_10032_1_1703 (ec57982_10032_1_2683 C m ec57982_10032_1_764 ec57982_10032_1_75 (ec57982_10032_1_2592 C m) (ec57982_10032_1_2848 C m)) (ec57982_10032_1_2687 C m ec57982_10032_1_159 ec57982_10032_1_76 ec57982_10032_1_1454 ec57982_10032_1_1457 (ec57982_10032_1_2686 C m ec57982_10032_1_72 ec57982_10032_1_1425 (nat_lit 4) (ec57982_10032_1_2679 C m ec57982_10032_1_849 ec57982_10032_1_72 (ec57982_10032_1_2603 C m) (ec57982_10032_1_2828 C m))) (ec57982_10032_1_2679 C m ec57982_10032_1_883 ec57982_10032_1_76 (ec57982_10032_1_2606 C m) (ec57982_10032_1_2808 C m))) ec57982_10032_1_540))) (ec57982_10032_1_2971 C m)

private theorem ec57982_10032_1_3030 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2554 C m) (Nat.add ec57982_10032_1_1800 ec57982_10032_1_1841) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2567 C m ec57982_10032_1_1800 ec57982_10032_1_1841 Bool.true Bool.true (ec57982_10032_1_2567 C m ec57982_10032_1_1667 ec57982_10032_1_1685 Bool.true Bool.false (ec57982_10032_1_2567 C m ec57982_10032_1_972 ec57982_10032_1_1530 Bool.true Bool.false (ec57982_10032_1_2575 C m ec57982_10032_1_908 Bool.true (nat_lit 38685626227668133557043199) (ec57982_10032_1_2568 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_817 (ec57982_10032_1_2581 C m) (ec57982_10032_1_2823 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57982_10032_1_2576 C m (ec57982_10032_1_1939 m) (ec57982_10032_1_1941 m) ec57982_10032_1_1082 ec57982_10032_1_1183 (ec57982_10032_1_2572 C m (ec57982_10032_1_1893 m) ec57982_10032_1_1025 (nat_lit 100) (ec57982_10032_1_2781 C m)) (ec57982_10032_1_2555 C m ec57982_10032_1_725 (ec57982_10032_1_1941 m) (ec57982_10032_1_2532 C m) (ec57982_10032_1_2557 C m)) (ec57982_10032_1_2033 m))) (ec57982_10032_1_2567 C m ec57982_10032_1_1324 ec57982_10032_1_1468 Bool.false Bool.false (ec57982_10032_1_2576 C m (ec57982_10032_1_2044 C m) (ec57982_10032_1_2052 C m) ec57982_10032_1_961 ec57982_10032_1_787 (ec57982_10032_1_2572 C m (ec57982_10032_1_2026 C m) ec57982_10032_1_887 (nat_lit 60) (ec57982_10032_1_2556 C m ec57982_10032_1_116 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2218 C m) (ec57982_10032_1_2805 C m))) (ec57982_10032_1_2555 C m (nat_lit 1) (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 154742504910672534370780508)) (ec57982_10032_1_2824 C m)) (ec57982_10032_1_2119 C m)) (ec57982_10032_1_2575 C m ec57982_10032_1_1430 Bool.false (nat_lit 59) (ec57982_10032_1_2576 C m (ec57982_10032_1_1924 C m) (ec57982_10032_1_1931 C m) ec57982_10032_1_986 ec57982_10032_1_928 (ec57982_10032_1_2556 C m ec57982_10032_1_388 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2369 C m) (ec57982_10032_1_2783 C m)) (ec57982_10032_1_2555 C m ec57982_10032_1_236 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2321 C m) (ec57982_10032_1_2798 C m)) (ec57982_10032_1_1950 C m))))) (ec57982_10032_1_2986 C threshold m genericMarker)

private theorem ec57982_10032_1_3031 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1629 ec57982_10032_1_1732) (Bool.or Bool.false Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2709 C m ec57982_10032_1_1629 ec57982_10032_1_1732 Bool.false Bool.true (ec57982_10032_1_2710 C m ec57982_10032_1_1614 Bool.false (nat_lit 257698037759) (ec57982_10032_1_2713 C m ec57982_10032_1_804 ec57982_10032_1_1012 ec57982_10032_1_1258 ec57982_10032_1_1254 (ec57982_10032_1_2715 C m ec57982_10032_1_756 ec57982_10032_1_1238 (nat_lit 1048576) (ec57982_10032_1_2706 C m ec57982_10032_1_96 ec57982_10032_1_756 (ec57982_10032_1_2060 m) (ec57982_10032_1_2894 C m))) (ec57982_10032_1_2707 C m ec57982_10032_1_179 ec57982_10032_1_1012 (ec57982_10032_1_2157 m) (ec57982_10032_1_2893 C m)) ec57982_10032_1_1739)) (ec57982_10032_1_2984 C threshold m genericMarker)

private theorem ec57982_10032_1_3032 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec57982_10032_1_1893 m)) (ec57982_10032_1_2148 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m) (Nat.add ec57982_10032_1_1800 ec57982_10032_1_1841) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec57982_10032_1_1893 m)) (ec57982_10032_1_2148 C m) (Nat.mul (nat_lit 128) ec57982_10032_1_1031) (ec57982_10032_1_775 ec57982_10032_1_676) (ec57982_10032_1_2566 C m (ec57982_10032_1_1893 m) ec57982_10032_1_1031 (nat_lit 128) (ec57982_10032_1_2782 C m)) (ec57982_10032_1_2556 C m ec57982_10032_1_676 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2467 C m) (ec57982_10032_1_2730 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec57982_10032_1_3030 C threshold m genericMarker)

private theorem ec57982_10032_1_3033 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1801 ec57982_10032_1_1812) (Bool.or Bool.false Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2976 C m (ec57982_10032_1_2907 C m)

private theorem ec57982_10032_1_3034 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 7) (ec57982_10032_1_1893 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec57982_10032_1_2148 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_74 (nat_lit 7) (nat_lit 0) (ec57982_10032_1_1893 m) (ec57982_10032_1_2148 C m) (ec57982_10032_1_2330 C threshold m genericMarker) (ec57982_10032_1_3032 C threshold m genericMarker)

private theorem ec57982_10032_1_3035 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1726 ec57982_10032_1_1786) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2915 C threshold m genericMarker (ec57982_10032_1_2985 C m)

private theorem ec57982_10032_1_3036 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) ec57982_10032_1_1856 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1834 ec57982_10032_1_1856) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2689 C m ec57982_10032_1_1834 ec57982_10032_1_1856 Bool.true Bool.false (ec57982_10032_1_3035 C threshold m genericMarker)

private theorem ec57982_10032_1_3039 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add ec57982_10032_1_1479 ec57982_10032_1_1161) Bool.false :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2662 C m) (ec57982_10032_1_1956 m ec57982_10032_1_835) (ec57982_10032_1_2189 C m) ec57982_10032_1_1479 ec57982_10032_1_1161 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2662 C m) (ec57982_10032_1_1918 m) ec57982_10032_1_835 ec57982_10032_1_1106 ec57982_10032_1_963 (ec57982_10032_1_2664 C m ec57982_10032_1_473 (ec57982_10032_1_1918 m) (ec57982_10032_1_2450 C m) (ec57982_10032_1_2812 C m)) (ec57982_10032_1_2667 C m ec57982_10032_1_802 ec57982_10032_1_897 (nat_lit 7) (ec57982_10032_1_2664 C m ec57982_10032_1_32 ec57982_10032_1_802 ec57982_10032_1_428 (ec57982_10032_1_2846 C m)))) (ec57982_10032_1_2660 C m ec57982_10032_1_653 (ec57982_10032_1_2189 C m) (ec57982_10032_1_2541 C m) (ec57982_10032_1_2778 C m)) (ec57982_10032_1_3034 C threshold m genericMarker)

private theorem ec57982_10032_1_3040 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.mul (Nat.succ (nat_lit 41838182399)) ec57982_10032_1_1665) Bool.false :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2672 C m ec57982_10032_1_1665 Bool.false (nat_lit 41838182399) (ec57982_10032_1_3039 C threshold m genericMarker)

private theorem ec57982_10032_1_3041 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) ec57982_10032_1_1495 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add ec57982_10032_1_1670 ec57982_10032_1_1495) (Bool.or Bool.false Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2671 C m ec57982_10032_1_1670 ec57982_10032_1_1495 Bool.false Bool.true (ec57982_10032_1_3040 C threshold m genericMarker)

private theorem ec57982_10032_1_3042 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1822 ec57982_10032_1_1806) (Bool.or Bool.false Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2709 C m ec57982_10032_1_1822 ec57982_10032_1_1806 Bool.false Bool.true (ec57982_10032_1_2709 C m ec57982_10032_1_1718 ec57982_10032_1_1733 Bool.false Bool.false (ec57982_10032_1_2712 C m (ec57982_10032_1_2182 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_10032_1_2151 C m)) ec57982_10032_1_1487 ec57982_10032_1_1501 (ec57982_10032_1_2706 C m ec57982_10032_1_932 (ec57982_10032_1_2182 C m) (ec57982_10032_1_2654 C m) (ec57982_10032_1_2825 C m)) (ec57982_10032_1_2706 C m ec57982_10032_1_976 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2675 C m) (ec57982_10032_1_2801 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec57982_10032_1_2099 C m)).1) (ec57982_10032_1_2717 C m (ec57982_10032_1_2047 C m) (ec57982_10032_1_2049 C m) ec57982_10032_1_1528 ec57982_10032_1_1508 (ec57982_10032_1_2715 C m (ec57982_10032_1_2019 C m) ec57982_10032_1_1518 (nat_lit 60) (ec57982_10032_1_2706 C m ec57982_10032_1_1101 (ec57982_10032_1_2019 C m) (ec57982_10032_1_2700 C m) (ec57982_10032_1_2708 C m))) (ec57982_10032_1_2707 C m ec57982_10032_1_1038 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2693 C m) (ec57982_10032_1_2767 C m)) (ec57982_10032_1_2120 C m))) (ec57982_10032_1_3031 C threshold m genericMarker)

private theorem ec57982_10032_1_3043 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) ec57982_10032_1_1861 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add ec57982_10032_1_1855 ec57982_10032_1_1861) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2709 C m ec57982_10032_1_1855 ec57982_10032_1_1861 Bool.true Bool.true (ec57982_10032_1_3042 C threshold m genericMarker)

private theorem ec57982_10032_1_3045 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1834 ec57982_10032_1_1856) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3036 C threshold m genericMarker (ec57982_10032_1_3027 C m)

private theorem ec57982_10032_1_3046 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) ec57982_10032_1_1867 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add ec57982_10032_1_1864 ec57982_10032_1_1867) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2689 C m ec57982_10032_1_1864 ec57982_10032_1_1867 Bool.true Bool.true (ec57982_10032_1_3045 C threshold m genericMarker)

private theorem ec57982_10032_1_3128 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2716 C m

private theorem ec57982_10032_1_3129 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2710 C m

private theorem ec57982_10032_1_3130 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2709 C m

private theorem ec57982_10032_1_3131 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1148 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2707 C m

private theorem ec57982_10032_1_3133 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2705 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2717 C m

private theorem ec57982_10032_1_3136 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2705 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2714 C m

private theorem ec57982_10032_1_3140 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1148 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2706 C m

private theorem ec57982_10032_1_3141 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2313 C threshold m genericMarker

private theorem ec57982_10032_1_3142 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2446 C threshold m genericMarker

private theorem ec57982_10032_1_3143 :
    ∀ (C m : Nat), Not (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)) → @LT.lt Real Real.instLT (ec57982_10032_1_1906 m) (ec57982_10032_1_3137 C m) :=
  fun (C m : Nat) (h : Not (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec57982_10032_1_3137 C m) (ec57982_10032_1_1906 m) h

private theorem ec57982_10032_1_3144 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)) → False :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m) (Nat.add ec57982_10032_1_1862 ec57982_10032_1_1869) (ec57982_10032_1_3130 C m ec57982_10032_1_1862 ec57982_10032_1_1869 Bool.true Bool.true (ec57982_10032_1_3130 C m ec57982_10032_1_1833 ec57982_10032_1_1851 Bool.true Bool.false (ec57982_10032_1_3130 C m ec57982_10032_1_1728 ec57982_10032_1_1782 Bool.true Bool.true (ec57982_10032_1_3130 C m ec57982_10032_1_1634 ec57982_10032_1_1248 Bool.true Bool.true (ec57982_10032_1_3128 C m (ec57982_10032_1_1998 m) (ec57982_10032_1_3134 C m) ec57982_10032_1_1223 ec57982_10032_1_1348 (ec57982_10032_1_3140 C m ec57982_10032_1_60 (ec57982_10032_1_1998 m) ec57982_10032_1_454 (ec57982_10032_1_2895 C m)) (ec57982_10032_1_3131 C m ec57982_10032_1_675 (ec57982_10032_1_3134 C m) (ec57982_10032_1_2405 m) (ec57982_10032_1_2881 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec57982_10032_1_1932 m) (ec57982_10032_1_3137 C m) (ec57982_10032_1_3143 C m h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1911 m) (ec57982_10032_1_1932 m) ((ec57982_10032_1_1949 m).1 (ec57982_10032_1_3141 C threshold m genericMarker)) (ec57982_10032_1_2331 m)))) (ec57982_10032_1_3129 C m ec57982_10032_1_1201 Bool.true (nat_lit 540427832052940799) (ec57982_10032_1_3128 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_1162 (ec57982_10032_1_2711 C m) (ec57982_10032_1_2897 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec57982_10032_1_3026 C threshold m genericMarker)) (ec57982_10032_1_3033 C m)) (ec57982_10032_1_3043 C threshold m genericMarker (ec57982_10032_1_3023 C threshold m genericMarker (ec57982_10032_1_3130 C m ec57982_10032_1_1777 ec57982_10032_1_1838 Bool.false Bool.false (ec57982_10032_1_3129 C m ec57982_10032_1_1775 Bool.false (nat_lit 59) (ec57982_10032_1_3133 C m (ec57982_10032_1_2042 C m) (ec57982_10032_1_3138 C m) ec57982_10032_1_1664 ec57982_10032_1_1517 (ec57982_10032_1_3136 C m (ec57982_10032_1_1892 m) (ec57982_10032_1_3135 C m) ec57982_10032_1_1275 ec57982_10032_1_1369 (ec57982_10032_1_3140 C m ec57982_10032_1_324 (ec57982_10032_1_1892 m) (ec57982_10032_1_2220 m) (ec57982_10032_1_2890 C m)) (ec57982_10032_1_3140 C m ec57982_10032_1_702 (ec57982_10032_1_3135 C m) (ec57982_10032_1_2495 C m) (ec57982_10032_1_2877 C m))) (ec57982_10032_1_3131 C m ec57982_10032_1_1101 (ec57982_10032_1_3138 C m) (ec57982_10032_1_2700 C m) (ec57982_10032_1_2708 C m)) (ec57982_10032_1_2084 C m (ec57982_10032_1_3142 C threshold m genericMarker)))) (ec57982_10032_1_3130 C m ec57982_10032_1_1767 ec57982_10032_1_1789 Bool.false Bool.false (ec57982_10032_1_2901 C m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_10032_1_1889 C m) (ec57982_10032_1_2140 C m)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1932 m) (ec57982_10032_1_3137 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1911 m) (ec57982_10032_1_1932 m) ((ec57982_10032_1_1949 m).2.2.1 (ec57982_10032_1_1951 m)) (ec57982_10032_1_2331 m)) (ec57982_10032_1_3143 C m h)))) (ec57982_10032_1_3133 C m (ec57982_10032_1_2196 C m) (ec57982_10032_1_3139 C m) ec57982_10032_1_1715 ec57982_10032_1_1502 (ec57982_10032_1_3136 C m (ec57982_10032_1_1929 m) (ec57982_10032_1_3132 C m) ec57982_10032_1_1459 ec57982_10032_1_1509 (ec57982_10032_1_3140 C m ec57982_10032_1_851 (ec57982_10032_1_1929 m) (ec57982_10032_1_2607 C m) (ec57982_10032_1_2850 C m)) (ec57982_10032_1_3140 C m ec57982_10032_1_1038 (ec57982_10032_1_3132 C m) (ec57982_10032_1_2693 C m) (ec57982_10032_1_2767 C m))) (ec57982_10032_1_3131 C m ec57982_10032_1_976 (ec57982_10032_1_3139 C m) (ec57982_10032_1_2675 C m) (ec57982_10032_1_2801 C m)) (ec57982_10032_1_2228 C m (ec57982_10032_1_2146 C m (ec57982_10032_1_3141 C threshold m genericMarker) (ec57982_10032_1_2103 C m (ec57982_10032_1_3142 C threshold m genericMarker)))))))))) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_3145 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @Classical.byContradiction (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)) (ec57982_10032_1_3144 C threshold m genericMarker)

private theorem ec57982_10032_1_3148 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2588 C m

private theorem ec57982_10032_1_3149 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2690 C m

private theorem ec57982_10032_1_3150 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2689 C m

private theorem ec57982_10032_1_3151 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_118 (ec57982_10032_1_2308 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2787 C m

private theorem ec57982_10032_1_3152 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) ec57982_10032_1_802 ec57982_10032_1_815 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_802) (Nat.mul n ec57982_10032_1_815) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2595 C m

private theorem ec57982_10032_1_3153 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_746 (ec57982_10032_1_2617 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2748 C m

private theorem ec57982_10032_1_3154 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2580 C m

private theorem ec57982_10032_1_3155 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_665 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2528 C m

private theorem ec57982_10032_1_3156 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (ec57982_10032_1_1915 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 ec57982_10032_1_93) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2847 C m

private theorem ec57982_10032_1_3157 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2536 C m

private theorem ec57982_10032_1_3159 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2672 C m

private theorem ec57982_10032_1_3161 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_789 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2856 C m

private theorem ec57982_10032_1_3164 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2661 C m

private theorem ec57982_10032_1_3165 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2587 C m

private theorem ec57982_10032_1_3166 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_738 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2573 C m

private theorem ec57982_10032_1_3169 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2535 C m

private theorem ec57982_10032_1_3170 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2685 C m

private theorem ec57982_10032_1_3173 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1100 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2683 C m

private theorem ec57982_10032_1_3174 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2857 C m

private theorem ec57982_10032_1_3176 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_345 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2488 C m

private theorem ec57982_10032_1_3177 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2583 C m

private theorem ec57982_10032_1_3179 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2684 C m

private theorem ec57982_10032_1_3180 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_719 (ec57982_10032_1_2533 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2732 C m

private theorem ec57982_10032_1_3181 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2669 C m

private theorem ec57982_10032_1_3183 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_323 (ec57982_10032_1_2241 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2795 C m

private theorem ec57982_10032_1_3184 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2584 C m

private theorem ec57982_10032_1_3186 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2473 C m

private theorem ec57982_10032_1_3188 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2686 C m

private theorem ec57982_10032_1_3190 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2585 C m

private theorem ec57982_10032_1_3192 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) (ec57982_10032_1_1918 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 ec57982_10032_1_323) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2796 C m

private theorem ec57982_10032_1_3194 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_994 (ec57982_10032_1_2619 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2788 C m

private theorem ec57982_10032_1_3195 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2564 C m

private theorem ec57982_10032_1_3197 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (ec57982_10032_1_1893 m) ec57982_10032_1_888 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec57982_10032_1_1893 m)) (Nat.mul n ec57982_10032_1_888) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2544 C m

private theorem ec57982_10032_1_3198 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2667 C m

private theorem ec57982_10032_1_3199 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2691 C m

private theorem ec57982_10032_1_3200 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2571 C m

private theorem ec57982_10032_1_3203 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2589 C m

private theorem ec57982_10032_1_3206 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2590 C m

private theorem ec57982_10032_1_3207 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2539 C m

private theorem ec57982_10032_1_3208 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2586 C m

private theorem ec57982_10032_1_3210 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_490 (ec57982_10032_1_2419 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2784 C m

private theorem ec57982_10032_1_3211 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2660 C m

private theorem ec57982_10032_1_3213 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2570 C m

private theorem ec57982_10032_1_3214 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2826 C m

private theorem ec57982_10032_1_3216 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_332 (ec57982_10032_1_2379 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2799 C m

private theorem ec57982_10032_1_3218 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2687 C m

private theorem ec57982_10032_1_3219 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 ec57982_10032_1_27) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2821 C m

private theorem ec57982_10032_1_3220 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) ec57982_10032_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 ec57982_10032_1_1) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2817 C m

private theorem ec57982_10032_1_3221 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_659 (ec57982_10032_1_2475 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2754 C m

private theorem ec57982_10032_1_3224 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_665 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2529 C m

private theorem ec57982_10032_1_3225 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2591 C m

private theorem ec57982_10032_1_3227 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (ec57982_10032_1_2173 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 ec57982_10032_1_361) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2833 C m

private theorem ec57982_10032_1_3228 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2688 C m

private theorem ec57982_10032_1_3229 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_361 (ec57982_10032_1_2332 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2834 C m

private theorem ec57982_10032_1_3230 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 ec57982_10032_1_490) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2785 C m

private theorem ec57982_10032_1_3231 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_660 (ec57982_10032_1_2461 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2757 C m

private theorem ec57982_10032_1_3232 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_840) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2673 C m

private theorem ec57982_10032_1_3233 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_194 (ec57982_10032_1_2050 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2803 C m

private theorem ec57982_10032_1_3234 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_591 (ec57982_10032_1_2432 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2773 C m

private theorem ec57982_10032_1_3235 :
    ∀ (C m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (ec57982_10032_1_1893 m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1893 m) y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2597 C m

private theorem ec57982_10032_1_3237 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2671 C m

private theorem ec57982_10032_1_3239 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_340 (ec57982_10032_1_2395 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2762 C m

private theorem ec57982_10032_1_3240 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2527 C m

private theorem ec57982_10032_1_3241 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_229 (ec57982_10032_1_2333 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2777 C m

private theorem ec57982_10032_1_3242 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2553 C m

private theorem ec57982_10032_1_3244 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_762 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2560 C m

private theorem ec57982_10032_1_3245 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2540 C m

private theorem ec57982_10032_1_3246 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2537 C m

private theorem ec57982_10032_1_3247 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_222 (ec57982_10032_1_2061 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2885 C m

private theorem ec57982_10032_1_3248 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1955 C m))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2119 C m

private theorem ec57982_10032_1_3249 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)) (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_665 ec57982_10032_1_340) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2761 C m

private theorem ec57982_10032_1_3253 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_1950 C m

private theorem ec57982_10032_1_3254 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2559 C m

private theorem ec57982_10032_1_3255 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_653 (ec57982_10032_1_2541 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2797 C m

private theorem ec57982_10032_1_3257 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2578 C m

private theorem ec57982_10032_1_3260 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2670 C m

private theorem ec57982_10032_1_3262 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2665 C m

private theorem ec57982_10032_1_3266 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_203 (ec57982_10032_1_2319 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2806 C m

private theorem ec57982_10032_1_3268 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_27 (ec57982_10032_1_2155 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2822 C m

private theorem ec57982_10032_1_3269 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2666 C m

private theorem ec57982_10032_1_3271 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2563 C m

private theorem ec57982_10032_1_3273 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) (ec57982_10032_1_1918 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1100 ec57982_10032_1_611) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2878 C m

private theorem ec57982_10032_1_3274 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1100 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2679 C m

private theorem ec57982_10032_1_3276 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2579 C m

private theorem ec57982_10032_1_3277 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_582 (ec57982_10032_1_2497 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2727 C m

private theorem ec57982_10032_1_3278 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)) (ec57982_10032_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_345 ec57982_10032_1_35) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2750 C m

private theorem ec57982_10032_1_3279 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_2132 C m) ec57982_10032_1_117)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2132 C m))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2242 C m

private theorem ec57982_10032_1_3280 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) (ec57982_10032_1_2148 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 ec57982_10032_1_659) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2755 C m

private theorem ec57982_10032_1_3281 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2577 C m

private theorem ec57982_10032_1_3282 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_789 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2664 C m

private theorem ec57982_10032_1_3283 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_59 (ec57982_10032_1_2160 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2794 C m

private theorem ec57982_10032_1_3284 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2677 C threshold m genericMarker

private theorem ec57982_10032_1_3285 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2526 C threshold m genericMarker

private theorem ec57982_10032_1_3286 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2411 C threshold m genericMarker

private theorem ec57982_10032_1_3287 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2148 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2892 C threshold m genericMarker

private theorem ec57982_10032_1_3288 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2388 C threshold m genericMarker

private theorem ec57982_10032_1_3289 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_247 (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2813 C threshold m genericMarker

private theorem ec57982_10032_1_3290 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2330 C threshold m genericMarker

private theorem ec57982_10032_1_3291 :
    ∀ (C m : Nat), Not (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) → @LT.lt Real Real.instLT (ec57982_10032_1_3222 C m) (ec57982_10032_1_3258 C m) :=
  fun (C m : Nat) (h : Not (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec57982_10032_1_3258 C m) (ec57982_10032_1_3222 C m) h

private theorem ec57982_10032_1_3293 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_323 (ec57982_10032_1_2241 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3183 C m

private theorem ec57982_10032_1_3295 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_194 (ec57982_10032_1_2050 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3233 C m

private theorem ec57982_10032_1_3296 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3188 C m

private theorem ec57982_10032_1_3297 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_3199 C m

private theorem ec57982_10032_1_3299 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)) (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_665 ec57982_10032_1_340) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3249 C m

private theorem ec57982_10032_1_3302 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3203 C m

private theorem ec57982_10032_1_3303 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_3177 C m

private theorem ec57982_10032_1_3304 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_27 (ec57982_10032_1_2155 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3268 C m

private theorem ec57982_10032_1_3305 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_229 (ec57982_10032_1_2333 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3241 C m

private theorem ec57982_10032_1_3306 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)) (ec57982_10032_1_2267 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_345 ec57982_10032_1_35) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3278 C m

private theorem ec57982_10032_1_3307 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_3228 C m

private theorem ec57982_10032_1_3308 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_203 (ec57982_10032_1_2319 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3266 C m

private theorem ec57982_10032_1_3309 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_994 (ec57982_10032_1_2619 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3194 C m

private theorem ec57982_10032_1_3312 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3165 C m

private theorem ec57982_10032_1_3313 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3195 C m

private theorem ec57982_10032_1_3315 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_582 (ec57982_10032_1_2497 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3277 C m

private theorem ec57982_10032_1_3316 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_3206 C m

private theorem ec57982_10032_1_3317 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_665 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3155 C m

private theorem ec57982_10032_1_3318 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3207 C m

private theorem ec57982_10032_1_3320 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_118 (ec57982_10032_1_2308 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3151 C m

private theorem ec57982_10032_1_3323 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_738 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3166 C m

private theorem ec57982_10032_1_3324 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1955 C m))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3248 C m

private theorem ec57982_10032_1_3327 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_660 (ec57982_10032_1_2461 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3231 C m

private theorem ec57982_10032_1_3329 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) (ec57982_10032_1_1918 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 ec57982_10032_1_323) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3192 C m

private theorem ec57982_10032_1_3330 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3254 C m

private theorem ec57982_10032_1_3331 :
    ∀ (C m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (ec57982_10032_1_1893 m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1893 m) y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3235 C m

private theorem ec57982_10032_1_3332 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3179 C m

private theorem ec57982_10032_1_3333 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_3281 C m

private theorem ec57982_10032_1_3334 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_659 (ec57982_10032_1_2475 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3221 C m

private theorem ec57982_10032_1_3335 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3148 C m

private theorem ec57982_10032_1_3338 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3150 C m

private theorem ec57982_10032_1_3340 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_3149 C m

private theorem ec57982_10032_1_3341 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_340 (ec57982_10032_1_2395 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3239 C m

private theorem ec57982_10032_1_3346 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 ec57982_10032_1_27) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3219 C m

private theorem ec57982_10032_1_3348 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) ec57982_10032_1_802 ec57982_10032_1_815 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_802) (Nat.mul n ec57982_10032_1_815) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3152 C m

private theorem ec57982_10032_1_3349 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1100 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3274 C m

private theorem ec57982_10032_1_3350 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) ec57982_10032_1_222 (ec57982_10032_1_2061 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3247 C m

private theorem ec57982_10032_1_3352 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_665 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3224 C m

private theorem ec57982_10032_1_3354 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3218 C m

private theorem ec57982_10032_1_3355 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3246 C m

private theorem ec57982_10032_1_3356 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3257 C m

private theorem ec57982_10032_1_3357 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_3271 C m

private theorem ec57982_10032_1_3358 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3253 C m

private theorem ec57982_10032_1_3359 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3200 C m

private theorem ec57982_10032_1_3360 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3208 C m

private theorem ec57982_10032_1_3361 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_490 (ec57982_10032_1_2419 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3210 C m

private theorem ec57982_10032_1_3362 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_591 (ec57982_10032_1_2432 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3234 C m

private theorem ec57982_10032_1_3363 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3169 C m

private theorem ec57982_10032_1_3364 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) ec57982_10032_1_719 (ec57982_10032_1_2533 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3180 C m

private theorem ec57982_10032_1_3365 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1100 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3173 C m

private theorem ec57982_10032_1_3366 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_332 (ec57982_10032_1_2379 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3216 C m

private theorem ec57982_10032_1_3367 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_3190 C m

private theorem ec57982_10032_1_3373 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2569 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_3184 C m

private theorem ec57982_10032_1_3375 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3242 C m

private theorem ec57982_10032_1_3376 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) ec57982_10032_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 ec57982_10032_1_1) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3220 C m

private theorem ec57982_10032_1_3379 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2682 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2682 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_3170 C m

private theorem ec57982_10032_1_3380 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_3245 C m

private theorem ec57982_10032_1_3382 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3240 C m

private theorem ec57982_10032_1_3383 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2569 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3225 C m

private theorem ec57982_10032_1_3387 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3276 C m

private theorem ec57982_10032_1_3388 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) ec57982_10032_1_59 (ec57982_10032_1_2160 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3283 C m

private theorem ec57982_10032_1_3390 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2531 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_3157 C m

private theorem ec57982_10032_1_3391 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3154 C m

private theorem ec57982_10032_1_3392 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 ec57982_10032_1_490) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3230 C m

private theorem ec57982_10032_1_3393 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2562 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2562 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_3213 C m

private theorem ec57982_10032_1_3394 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3214 C m

private theorem ec57982_10032_1_3395 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_345 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3176 C m

private theorem ec57982_10032_1_3396 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) (ec57982_10032_1_2148 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762 ec57982_10032_1_659) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3280 C m

private theorem ec57982_10032_1_3397 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (ec57982_10032_1_1893 m) ec57982_10032_1_888 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2531 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec57982_10032_1_1893 m)) (Nat.mul n ec57982_10032_1_888) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3197 C m

private theorem ec57982_10032_1_3398 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_762 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3244 C m

private theorem ec57982_10032_1_3400 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)) (ec57982_10032_1_1918 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1100 ec57982_10032_1_611) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3273 C m

private theorem ec57982_10032_1_3401 :
    ∀ (C m : Nat), Not (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) → @LT.lt Real Real.instLT (ec57982_10032_1_3222 C m) (ec57982_10032_1_3258 C m) :=
  fun (C m : Nat) (h : Not (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m))) ↦ ec57982_10032_1_3291 C m h

private theorem ec57982_10032_1_3402 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_247 (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3289 C threshold m genericMarker

private theorem ec57982_10032_1_3403 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3290 C threshold m genericMarker

private theorem ec57982_10032_1_3404 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2148 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3287 C threshold m genericMarker

private theorem ec57982_10032_1_3405 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3284 C threshold m genericMarker

private theorem ec57982_10032_1_3406 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) (ec57982_10032_1_619 C)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3288 C threshold m genericMarker

private theorem ec57982_10032_1_3407 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3285 C threshold m genericMarker

private theorem ec57982_10032_1_3408 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3286 C threshold m genericMarker

private theorem ec57982_10032_1_3409 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_1964 C m (ec57982_10032_1_3267 C m) → @LT.lt Real Real.instLT (ec57982_10032_1_1940 m) (ec57982_10032_1_3381 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : ec57982_10032_1_1964 C m (ec57982_10032_1_3267 C m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec57982_10032_1_3381 C m) (ec57982_10032_1_1940 m) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_3381 C m) (ec57982_10032_1_1940 m)) (ec57982_10032_1_3292 C m) (ec57982_10032_1_1992 m) (ec57982_10032_1_99 (nat_lit 9) (ec57982_10032_1_3381 C m) (ec57982_10032_1_1893 m) (ec57982_10032_1_3404 C threshold m genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m) (Nat.add ec57982_10032_1_1804 ec57982_10032_1_1835) (ec57982_10032_1_1992 m) (ec57982_10032_1_3292 C m) (Nat.add ec57982_10032_1_997 ec57982_10032_1_909) (ec57982_10032_1_769 ec57982_10032_1_660) (ec57982_10032_1_3302 C m (ec57982_10032_1_1918 m) ec57982_10032_1_847 ec57982_10032_1_997 ec57982_10032_1_909 (ec57982_10032_1_3329 C m) (ec57982_10032_1_3348 C m (nat_lit 9) (ec57982_10032_1_3376 C m))) (ec57982_10032_1_3323 C m ec57982_10032_1_660 (ec57982_10032_1_3292 C m) (ec57982_10032_1_3319 C m) (ec57982_10032_1_3364 C m)) (nat_lit 199) (@Eq.refl Bool Bool.true) (ec57982_10032_1_3383 C m ec57982_10032_1_1804 ec57982_10032_1_1835 Bool.true Bool.true (ec57982_10032_1_3383 C m ec57982_10032_1_1582 ec57982_10032_1_1745 Bool.true Bool.false (ec57982_10032_1_3383 C m ec57982_10032_1_921 ec57982_10032_1_1355 Bool.true Bool.true (ec57982_10032_1_3367 C m ec57982_10032_1_833 Bool.true (nat_lit 5534023222112865482489) (ec57982_10032_1_3316 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_797 (ec57982_10032_1_3360 C m) (ec57982_10032_1_3394 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57982_10032_1_3367 C m ec57982_10032_1_1320 Bool.true (nat_lit 32) (ec57982_10032_1_3316 C m ec57982_10032_1_838 ec57982_10032_1_275 ec57982_10032_1_891 ec57982_10032_1_839 (ec57982_10032_1_3312 C m ec57982_10032_1_802 ec57982_10032_1_850 (nat_lit 100) (ec57982_10032_1_3323 C m ec57982_10032_1_1 ec57982_10032_1_802 ec57982_10032_1_426 (ec57982_10032_1_2810 C m))) (ec57982_10032_1_3335 C m ec57982_10032_1_151 ec57982_10032_1_797 (nat_lit 70) (ec57982_10032_1_3394 C m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (ec57982_10032_1_3383 C m ec57982_10032_1_1558 ec57982_10032_1_1542 Bool.false Bool.false (ec57982_10032_1_3367 C m ec57982_10032_1_1525 Bool.false (nat_lit 99) (ec57982_10032_1_3373 C m (ec57982_10032_1_3351 C m) (ec57982_10032_1_3399 C m) ec57982_10032_1_1169 ec57982_10032_1_1072 (ec57982_10032_1_3323 C m ec57982_10032_1_719 (ec57982_10032_1_3351 C m) (ec57982_10032_1_3342 C m) (ec57982_10032_1_3359 C m)) (ec57982_10032_1_3356 C m ec57982_10032_1_591 (ec57982_10032_1_3399 C m) (ec57982_10032_1_3294 C m) (ec57982_10032_1_3327 C m)) (ec57982_10032_1_2015 C m))) (ec57982_10032_1_3367 C m ec57982_10032_1_1516 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_3344 C m) (ec57982_10032_1_3370 C m) (ec57982_10032_1_3167 C m) ec57982_10032_1_1029 ec57982_10032_1_1175 (ec57982_10032_1_3323 C m ec57982_10032_1_506 (ec57982_10032_1_3370 C m) (ec57982_10032_1_3377 C m) (ec57982_10032_1_3362 C m)) (ec57982_10032_1_3335 C m (ec57982_10032_1_3292 C m) ec57982_10032_1_1120 (nat_lit 2) (ec57982_10032_1_3356 C m ec57982_10032_1_660 (ec57982_10032_1_3292 C m) (ec57982_10032_1_3319 C m) (ec57982_10032_1_3364 C m))) (ec57982_10032_1_3279 C m))))) (ec57982_10032_1_3383 C m ec57982_10032_1_1762 ec57982_10032_1_1783 Bool.false Bool.true (ec57982_10032_1_3383 C m ec57982_10032_1_1645 ec57982_10032_1_1481 Bool.false Bool.false (ec57982_10032_1_3367 C m ec57982_10032_1_1633 Bool.false (nat_lit 99) (ec57982_10032_1_3373 C m (ec57982_10032_1_2161 C m) (ec57982_10032_1_3351 C m) ec57982_10032_1_1370 ec57982_10032_1_1177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_3344 C m) (ec57982_10032_1_3384 C m) (ec57982_10032_1_1995 m) ec57982_10032_1_874 ec57982_10032_1_951 (ec57982_10032_1_3323 C m ec57982_10032_1_135 (ec57982_10032_1_3384 C m) ec57982_10032_1_1188 (ec57982_10032_1_3295 C m)) (ec57982_10032_1_3323 C m ec57982_10032_1_194 (ec57982_10032_1_1995 m) (ec57982_10032_1_3368 C m) (ec57982_10032_1_3293 C m))) (ec57982_10032_1_3356 C m ec57982_10032_1_719 (ec57982_10032_1_3351 C m) (ec57982_10032_1_3342 C m) (ec57982_10032_1_3359 C m)) (ec57982_10032_1_2741 C m))) (ec57982_10032_1_3367 C m ec57982_10032_1_1461 Bool.false (nat_lit 99) (ec57982_10032_1_3373 C m (ec57982_10032_1_1988 m) (ec57982_10032_1_1995 m) ec57982_10032_1_1035 ec57982_10032_1_946 (ec57982_10032_1_3312 C m (ec57982_10032_1_1918 m) ec57982_10032_1_985 (nat_lit 5) (ec57982_10032_1_3323 C m ec57982_10032_1_323 (ec57982_10032_1_1918 m) (ec57982_10032_1_2241 C m) (ec57982_10032_1_2786 C m))) (ec57982_10032_1_3356 C m ec57982_10032_1_194 (ec57982_10032_1_1995 m) (ec57982_10032_1_3368 C m) (ec57982_10032_1_3293 C m)) (ec57982_10032_1_2621 m)))) (ec57982_10032_1_3383 C m ec57982_10032_1_1006 ec57982_10032_1_1752 Bool.false Bool.true (ec57982_10032_1_3367 C m ec57982_10032_1_948 Bool.false (nat_lit 99) (ec57982_10032_1_3303 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_3384 C m) (nat_lit 0) ec57982_10032_1_885 (ec57982_10032_1_3360 C m) (ec57982_10032_1_3356 C m ec57982_10032_1_135 (ec57982_10032_1_3384 C m) ec57982_10032_1_1188 (ec57982_10032_1_3295 C m)) ((ec57982_10032_1_2021 C m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1 (ec57982_10032_1_1981 m (ec57982_10032_1_3408 C threshold m genericMarker))))) (ec57982_10032_1_3383 C m ec57982_10032_1_1402 ec57982_10032_1_1644 Bool.true Bool.false (ec57982_10032_1_3367 C m ec57982_10032_1_1361 Bool.true (nat_lit 299) (ec57982_10032_1_3316 C m ec57982_10032_1_247 (ec57982_10032_1_1918 m) ec57982_10032_1_845 ec57982_10032_1_997 (ec57982_10032_1_3312 C m ec57982_10032_1_151 ec57982_10032_1_786 (nat_lit 18446744073709551616) (ec57982_10032_1_3323 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22136092888451461957200)) (ec57982_10032_1_2816 C m))) (ec57982_10032_1_3329 C m) (ec57982_10032_1_3402 C threshold m genericMarker))) (ec57982_10032_1_3367 C m ec57982_10032_1_1632 Bool.false (nat_lit 99) (ec57982_10032_1_3303 C m (ec57982_10032_1_3399 C m) (ec57982_10032_1_2222 C m ec57982_10032_1_830) ec57982_10032_1_1096 ec57982_10032_1_1422 (ec57982_10032_1_3323 C m ec57982_10032_1_591 (ec57982_10032_1_3399 C m) (ec57982_10032_1_3294 C m) (ec57982_10032_1_3327 C m)) (ec57982_10032_1_3302 C m (ec57982_10032_1_3370 C m) ec57982_10032_1_830 ec57982_10032_1_1023 ec57982_10032_1_899 (ec57982_10032_1_3356 C m ec57982_10032_1_506 (ec57982_10032_1_3370 C m) (ec57982_10032_1_3377 C m) (ec57982_10032_1_3362 C m)) (ec57982_10032_1_3348 C m (nat_lit 15) (ec57982_10032_1_3376 C m))) (ec57982_10032_1_99 (nat_lit 15) (ec57982_10032_1_3389 C m) (ec57982_10032_1_3252 C m) (ec57982_10032_1_3406 C threshold m genericMarker) h)))))))))

private theorem ec57982_10032_1_3410 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_1964 C m (ec57982_10032_1_3267 C m) → @LT.lt Real Real.instLT ec57982_10032_1_270 (ec57982_10032_1_152 C) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : ec57982_10032_1_1964 C m (ec57982_10032_1_3267 C m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec57982_10032_1_152 C) ec57982_10032_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_152 C) ec57982_10032_1_270) (ec57982_10032_1_3328 C m) (ec57982_10032_1_1916 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec57982_10032_1_1893 m) (ec57982_10032_1_152 C) ec57982_10032_1_270 (ec57982_10032_1_3328 C m) (ec57982_10032_1_1916 m) (ec57982_10032_1_1904 m (nat_lit 15) (ec57982_10032_1_78 C) (ec57982_10032_1_3339 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec57982_10032_1_1912 m (ec57982_10032_1_78 C)) (ec57982_10032_1_3339 C m) (ec57982_10032_1_3298 C m) (ec57982_10032_1_1909 m (ec57982_10032_1_78 C) (ec57982_10032_1_1921 m) (ec57982_10032_1_708 C) (ec57982_10032_1_3298 C m) (ec57982_10032_1_1902 m) (ec57982_10032_1_113 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec57982_10032_1_1893 m) ec57982_10032_1_151 (ec57982_10032_1_708 C) (ec57982_10032_1_708 C) (ec57982_10032_1_736 C))) (ec57982_10032_1_105 C (ec57982_10032_1_1893 m) (ec57982_10032_1_708 C) (ec57982_10032_1_1921 m) (ec57982_10032_1_3298 C m) (ec57982_10032_1_113 C) (ec57982_10032_1_1902 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec57982_10032_1_1893 m) (ec57982_10032_1_708 C) ec57982_10032_1_151 (ec57982_10032_1_708 C) (ec57982_10032_1_731 C))))) (ec57982_10032_1_1904 m (nat_lit 88) ec57982_10032_1_151 (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec57982_10032_1_1921 m) (ec57982_10032_1_1893 m) (ec57982_10032_1_1921 m) (ec57982_10032_1_1909 m ec57982_10032_1_151 (ec57982_10032_1_1921 m) ec57982_10032_1_151 (ec57982_10032_1_1921 m) (ec57982_10032_1_1902 m) ec57982_10032_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec57982_10032_1_1921 m))) (ec57982_10032_1_1902 m))) (ec57982_10032_1_3403 C threshold m genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m) (Nat.add ec57982_10032_1_1743 ec57982_10032_1_1795) (ec57982_10032_1_1916 m) (ec57982_10032_1_3328 C m) (Nat.mul (nat_lit 88) ec57982_10032_1_888) (Nat.mul (nat_lit 15) ec57982_10032_1_816) (ec57982_10032_1_3397 C m (nat_lit 88) (ec57982_10032_1_3299 C m)) (ec57982_10032_1_3318 C m (ec57982_10032_1_3339 C m) ec57982_10032_1_816 (nat_lit 15) (ec57982_10032_1_3352 C m ec57982_10032_1_229 (ec57982_10032_1_3339 C m) (ec57982_10032_1_3386 C m) (ec57982_10032_1_3341 C m))) (nat_lit 3) (@Eq.refl Bool Bool.true) (ec57982_10032_1_3355 C m ec57982_10032_1_1743 ec57982_10032_1_1795 Bool.false Bool.true (ec57982_10032_1_3355 C m ec57982_10032_1_1407 ec57982_10032_1_1617 Bool.false Bool.false (ec57982_10032_1_3390 C m (ec57982_10032_1_1941 m) (ec57982_10032_1_1939 m) ec57982_10032_1_1004 ec57982_10032_1_952 (ec57982_10032_1_3352 C m ec57982_10032_1_582 (ec57982_10032_1_1941 m) (ec57982_10032_1_3326 C m) (ec57982_10032_1_3382 C m)) (ec57982_10032_1_3397 C m (nat_lit 100) (ec57982_10032_1_3299 C m)) (ec57982_10032_1_2033 m)) (ec57982_10032_1_3355 C m ec57982_10032_1_1219 ec57982_10032_1_1310 Bool.false Bool.false (ec57982_10032_1_3390 C m (ec57982_10032_1_3345 C m) (ec57982_10032_1_3310 C m) ec57982_10032_1_691 ec57982_10032_1_798 (ec57982_10032_1_3352 C m (nat_lit 1) (ec57982_10032_1_3345 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2780)) (ec57982_10032_1_3388 C m)) (ec57982_10032_1_2534 C m (ec57982_10032_1_3311 C m) ec57982_10032_1_759 (nat_lit 60) (ec57982_10032_1_3317 C m ec57982_10032_1_59 (ec57982_10032_1_3311 C m) (ec57982_10032_1_3301 C m) (ec57982_10032_1_3320 C m))) (ec57982_10032_1_3324 C m)) (ec57982_10032_1_3380 C m ec57982_10032_1_1271 Bool.false (nat_lit 59) (ec57982_10032_1_3390 C m (ec57982_10032_1_3343 C m) (ec57982_10032_1_3339 C m) ec57982_10032_1_779 ec57982_10032_1_856 (ec57982_10032_1_3352 C m ec57982_10032_1_118 (ec57982_10032_1_3343 C m) (ec57982_10032_1_3353 C m) (ec57982_10032_1_3305 C m)) (ec57982_10032_1_3317 C m ec57982_10032_1_229 (ec57982_10032_1_3339 C m) (ec57982_10032_1_3386 C m) (ec57982_10032_1_3341 C m)) (ec57982_10032_1_3358 C m))))) (ec57982_10032_1_3355 C m ec57982_10032_1_1522 ec57982_10032_1_1719 Bool.false Bool.true (ec57982_10032_1_3380 C m ec57982_10032_1_1511 Bool.false (nat_lit 59) (ec57982_10032_1_3390 C m (ec57982_10032_1_3311 C m) (ec57982_10032_1_3374 C m) ec57982_10032_1_739 ec57982_10032_1_1287 (ec57982_10032_1_3352 C m ec57982_10032_1_59 (ec57982_10032_1_3311 C m) (ec57982_10032_1_3301 C m) (ec57982_10032_1_3320 C m)) (ec57982_10032_1_3363 C m (ec57982_10032_1_1893 m) (ec57982_10032_1_3343 C m) ec57982_10032_1_888 ec57982_10032_1_777 (ec57982_10032_1_3299 C m) (ec57982_10032_1_3317 C m ec57982_10032_1_118 (ec57982_10032_1_3343 C m) (ec57982_10032_1_3353 C m) (ec57982_10032_1_3305 C m))) (ec57982_10032_1_3407 C threshold m genericMarker))) (ec57982_10032_1_3355 C m ec57982_10032_1_1561 ec57982_10032_1_1392 Bool.false Bool.true (ec57982_10032_1_3390 C m (ec57982_10032_1_3381 C m) (ec57982_10032_1_3378 C m) ec57982_10032_1_954 ec57982_10032_1_1288 (ec57982_10032_1_3352 C m ec57982_10032_1_455 (ec57982_10032_1_3381 C m) (ec57982_10032_1_3321 C m) (ec57982_10032_1_3315 C m)) (ec57982_10032_1_3363 C m (ec57982_10032_1_1941 m) (ec57982_10032_1_3345 C m) ec57982_10032_1_993 ec57982_10032_1_698 (ec57982_10032_1_3317 C m ec57982_10032_1_582 (ec57982_10032_1_1941 m) (ec57982_10032_1_3326 C m) (ec57982_10032_1_3382 C m)) (ec57982_10032_1_3317 C m (nat_lit 1) (ec57982_10032_1_3345 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2780)) (ec57982_10032_1_3388 C m))) (ec57982_10032_1_3405 C threshold m genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2531 C m) (ec57982_10032_1_1940 m) (ec57982_10032_1_3381 C m) ec57982_10032_1_941 ec57982_10032_1_939 (ec57982_10032_1_3318 C m (ec57982_10032_1_1893 m) ec57982_10032_1_914 (nat_lit 512) (ec57982_10032_1_3352 C m ec57982_10032_1_340 (ec57982_10032_1_1893 m) (ec57982_10032_1_2395 C m) (ec57982_10032_1_2746 C m))) (ec57982_10032_1_3317 C m ec57982_10032_1_455 (ec57982_10032_1_3381 C m) (ec57982_10032_1_3321 C m) (ec57982_10032_1_3315 C m)) (ec57982_10032_1_3409 C threshold m genericMarker h)))))))

private theorem ec57982_10032_1_3411 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3164 C m

private theorem ec57982_10032_1_3412 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3262 C m

private theorem ec57982_10032_1_3413 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_840) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3232 C m

private theorem ec57982_10032_1_3414 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (ec57982_10032_1_2173 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 ec57982_10032_1_361) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3227 C m

private theorem ec57982_10032_1_3415 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_789 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3282 C m

private theorem ec57982_10032_1_3416 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_3260 C m

private theorem ec57982_10032_1_3421 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2465 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3186 C m

private theorem ec57982_10032_1_3423 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_3159 C m

private theorem ec57982_10032_1_3424 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3181 C m

private theorem ec57982_10032_1_3425 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_653 (ec57982_10032_1_2541 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3255 C m

private theorem ec57982_10032_1_3429 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3198 C m

private theorem ec57982_10032_1_3431 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (ec57982_10032_1_1915 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 ec57982_10032_1_93) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3156 C m

private theorem ec57982_10032_1_3432 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3174 C m

private theorem ec57982_10032_1_3433 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_361 (ec57982_10032_1_2332 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3229 C m

private theorem ec57982_10032_1_3434 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) ec57982_10032_1_746 (ec57982_10032_1_2617 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3153 C m

private theorem ec57982_10032_1_3435 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3211 C m

private theorem ec57982_10032_1_3437 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3237 C m

private theorem ec57982_10032_1_3438 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_789 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3161 C m

private theorem ec57982_10032_1_3440 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2662 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2662 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_3269 C m

private theorem ec57982_10032_1_3442 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) → False :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec57982_10032_1_3222 C m) (ec57982_10032_1_3267 C m) (fun (h_1 : ec57982_10032_1_1964 C m (ec57982_10032_1_3267 C m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m) (Nat.add ec57982_10032_1_1864 ec57982_10032_1_1867) (ec57982_10032_1_3046 C threshold m genericMarker (ec57982_10032_1_3338 C m ec57982_10032_1_1853 ec57982_10032_1_1860 Bool.true Bool.true (ec57982_10032_1_3338 C m ec57982_10032_1_1805 ec57982_10032_1_1820 Bool.false Bool.true (ec57982_10032_1_3338 C m ec57982_10032_1_1706 ec57982_10032_1_1679 Bool.false Bool.false (ec57982_10032_1_3307 C m ec57982_10032_1_1699 Bool.false (nat_lit 39321599) (ec57982_10032_1_3379 C m ec57982_10032_1_76 ec57982_10032_1_141 ec57982_10032_1_1450 ec57982_10032_1_1437 (ec57982_10032_1_3365 C m ec57982_10032_1_883 ec57982_10032_1_76 (ec57982_10032_1_2606 C m) (ec57982_10032_1_2808 C m)) (ec57982_10032_1_3296 C m ec57982_10032_1_73 ec57982_10032_1_1388 (nat_lit 4) (ec57982_10032_1_3349 C m ec57982_10032_1_799 ec57982_10032_1_73 (ec57982_10032_1_2598 C m) (ec57982_10032_1_2835 C m))) ec57982_10032_1_252)) (ec57982_10032_1_3307 C m ec57982_10032_1_1675 Bool.false
    (nat_lit 74) (ec57982_10032_1_3340 C m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec57982_10032_1_143 C)) (ec57982_10032_1_859 C) ec57982_10032_1_1490 ec57982_10032_1_1242 (ec57982_10032_1_3332 C m (ec57982_10032_1_143 C) ec57982_10032_1_1472 (nat_lit 1048576) (ec57982_10032_1_3365 C m ec57982_10032_1_958 (ec57982_10032_1_143 C) (ec57982_10032_1_3369 C m) (ec57982_10032_1_3309 C m))) (ec57982_10032_1_3349 C m ec57982_10032_1_222 (ec57982_10032_1_859 C) (ec57982_10032_1_2061 C m) (ec57982_10032_1_2883 C m)) (ec57982_10032_1_924 C (ec57982_10032_1_143 C) (ec57982_10032_1_901 C (ec57982_10032_1_257 C) ec57982_10032_1_163 (ec57982_10032_1_1556 C))).1))) (ec57982_10032_1_3338 C m ec57982_10032_1_1654 ec57982_10032_1_1771 Bool.true Bool.false (ec57982_10032_1_3307 C m ec57982_10032_1_1639 Bool.true (nat_lit 39321599) (ec57982_10032_1_3297 C m (ec57982_10032_1_3399 C m) (ec57982_10032_1_3385 C m) ec57982_10032_1_1316 ec57982_10032_1_1252 (ec57982_10032_1_3365 C m ec57982_10032_1_638 (ec57982_10032_1_3399 C m) (ec57982_10032_1_2515 C m) (ec57982_10032_1_2864 C m)) (ec57982_10032_1_3349 C m ec57982_10032_1_383 (ec57982_10032_1_3385 C m) (ec57982_10032_1_2178 C m) (ec57982_10032_1_2880 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec57982_10032_1_3389 C m) (ec57982_10032_1_3372 C m) (ec57982_10032_1_3401 C m h) (ec57982_10032_1_3406 C threshold m genericMarker)))) (ec57982_10032_1_2908 C threshold m genericMarker))) (ec57982_10032_1_3338 C m ec57982_10032_1_1813 ec57982_10032_1_1842 Bool.true Bool.true
    (ec57982_10032_1_3338 C m ec57982_10032_1_1622 ec57982_10032_1_1754 Bool.true Bool.false (ec57982_10032_1_3307 C m ec57982_10032_1_1603 Bool.true (nat_lit 348651444) (ec57982_10032_1_3297 C m ec57982_10032_1_247 (ec57982_10032_1_1918 m) ec57982_10032_1_1170 ec57982_10032_1_1292 (ec57982_10032_1_3332 C m ec57982_10032_1_151 ec57982_10032_1_1150 (nat_lit 18446744073709551616) (ec57982_10032_1_3365 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25725935907376086734344847660)) (ec57982_10032_1_2888 C m))) (ec57982_10032_1_3400 C m) (ec57982_10032_1_3402 C threshold m genericMarker))) (ec57982_10032_1_3307 C m ec57982_10032_1_1749 Bool.false (nat_lit 78643199) (ec57982_10032_1_3379 C m (ec57982_10032_1_3336 C m) (ec57982_10032_1_2001 C m) ec57982_10032_1_1221 ec57982_10032_1_1684 (ec57982_10032_1_3365 C m ec57982_10032_1_95 (ec57982_10032_1_3336 C m) ec57982_10032_1_1190 (ec57982_10032_1_3350 C m)) (ec57982_10032_1_3354 C m (ec57982_10032_1_143 C) (ec57982_10032_1_1918 m) ec57982_10032_1_1476 ec57982_10032_1_1292 (ec57982_10032_1_3349 C m ec57982_10032_1_958 (ec57982_10032_1_143 C) (ec57982_10032_1_3369 C m) (ec57982_10032_1_3309 C m)) (ec57982_10032_1_3400 C m)) (ec57982_10032_1_2054 C m (ec57982_10032_1_1952 C m (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C) (Nat.add ec57982_10032_1_541 ec57982_10032_1_781) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec57982_10032_1_78 C) (nat_lit 0) (ec57982_10032_1_160 ec57982_10032_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_934 C)) (ec57982_10032_1_929 C ec57982_10032_1_18 (ec57982_10032_1_78 C) ec57982_10032_1_439 (ec57982_10032_1_962 C)) (nat_lit 14) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_934 C) ec57982_10032_1_541 ec57982_10032_1_781 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_934 C) ec57982_10032_1_393 Bool.false (nat_lit 87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_934 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_934 C)) (ec57982_10032_1_947 C (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 412)) (ec57982_10032_1_1537 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_934 C) ec57982_10032_1_270 (ec57982_10032_1_152 C) ec57982_10032_1_314 ec57982_10032_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_934 C) ec57982_10032_1_151 ec57982_10032_1_171 (nat_lit 88) (ec57982_10032_1_929 C (nat_lit 1) ec57982_10032_1_151
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 412)) (ec57982_10032_1_1537 C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_934 C) (ec57982_10032_1_78 C) ec57982_10032_1_315 (nat_lit 15) (ec57982_10032_1_947 C ec57982_10032_1_18 (ec57982_10032_1_78 C) ec57982_10032_1_439 (ec57982_10032_1_962 C))) (ec57982_10032_1_3410 C threshold m genericMarker h_1)))) (ec57982_10032_1_3403 C threshold m genericMarker)))))) (ec57982_10032_1_3338 C m ec57982_10032_1_1676 ec57982_10032_1_1824 Bool.true Bool.false (ec57982_10032_1_3307 C m ec57982_10032_1_1673 Bool.true (nat_lit 2621439) (ec57982_10032_1_3297 C m (ec57982_10032_1_1990 m) (ec57982_10032_1_3347 C m) ec57982_10032_1_1327 ec57982_10032_1_1367 (ec57982_10032_1_3332 C m (ec57982_10032_1_1918 m) ec57982_10032_1_1286 (nat_lit 163) (ec57982_10032_1_3365 C m ec57982_10032_1_611 (ec57982_10032_1_1918 m) (ec57982_10032_1_2480 C m) (ec57982_10032_1_2872 C m))) (ec57982_10032_1_3296 C m (ec57982_10032_1_3351 C m) ec57982_10032_1_1344 (nat_lit 15) (ec57982_10032_1_3349 C m ec57982_10032_1_712 (ec57982_10032_1_3351 C m) (ec57982_10032_1_2542 C m) (ec57982_10032_1_2858 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec57982_10032_1_1918 m) ec57982_10032_1_251 (ec57982_10032_1_730 C) (ec57982_10032_1_1990 m) (ec57982_10032_1_3347 C m) (ec57982_10032_1_1965 m (nat_lit 163) ec57982_10032_1_151 (ec57982_10032_1_1918 m) (ec57982_10032_1_2496 m)) (ec57982_10032_1_1965 m (nat_lit 15) (ec57982_10032_1_690 C)
    (ec57982_10032_1_3351 C m) (ec57982_10032_1_2653 C m)) (ec57982_10032_1_3408 C threshold m genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C) (Nat.add ec57982_10032_1_996 ec57982_10032_1_1598) ec57982_10032_1_251 (ec57982_10032_1_730 C) (Nat.mul (nat_lit 163) ec57982_10032_1_512) (Nat.mul (nat_lit 15) ec57982_10032_1_715) (ec57982_10032_1_1547 C ec57982_10032_1_151 ec57982_10032_1_512 (nat_lit 163) (ec57982_10032_1_1527 C (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 832)) (ec57982_10032_1_1843 C))) (ec57982_10032_1_1544 C (ec57982_10032_1_690 C) ec57982_10032_1_715 (nat_lit 15) (ec57982_10032_1_1529 C ec57982_10032_1_172 (ec57982_10032_1_690 C) (ec57982_10032_1_1136 C) (ec57982_10032_1_1531 C))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec57982_10032_1_1545 C ec57982_10032_1_996 ec57982_10032_1_1598 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_1526 C) ec57982_10032_1_270 (ec57982_10032_1_152 C) ec57982_10032_1_626 ec57982_10032_1_668 (ec57982_10032_1_1627 C (nat_lit 88) (ec57982_10032_1_1852 C)) (ec57982_10032_1_1547 C (ec57982_10032_1_78 C) ec57982_10032_1_628 (nat_lit 15) (ec57982_10032_1_1527 C ec57982_10032_1_54 (ec57982_10032_1_78 C) ec57982_10032_1_444 (ec57982_10032_1_1828 C))) (ec57982_10032_1_3410 C threshold m genericMarker h_1)) (ec57982_10032_1_1545 C ec57982_10032_1_1065 ec57982_10032_1_1333 Bool.false Bool.false
    (ec57982_10032_1_1539 C ec57982_10032_1_999 Bool.false (nat_lit 14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_1526 C) ec57982_10032_1_244 ec57982_10032_1_291 ec57982_10032_1_597 ec57982_10032_1_642 (ec57982_10032_1_1627 C (nat_lit 5) (ec57982_10032_1_1852 C)) (ec57982_10032_1_1527 C ec57982_10032_1_129 ec57982_10032_1_291 (ec57982_10032_1_770 C) (ec57982_10032_1_1794 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec57982_10032_1_291 ec57982_10032_1_244 ec57982_10032_1_858))) (ec57982_10032_1_1539 C ec57982_10032_1_1305 Bool.false (nat_lit 14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_1526 C) (ec57982_10032_1_575 C) (ec57982_10032_1_690 C) ec57982_10032_1_984 ec57982_10032_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_1526 C) (ec57982_10032_1_78 C) ec57982_10032_1_291 ec57982_10032_1_617 ec57982_10032_1_662 (ec57982_10032_1_1529 C ec57982_10032_1_54 (ec57982_10032_1_78 C) ec57982_10032_1_444 (ec57982_10032_1_1828 C)) (ec57982_10032_1_1529 C ec57982_10032_1_129 ec57982_10032_1_291 (ec57982_10032_1_770 C) (ec57982_10032_1_1794 C))) (ec57982_10032_1_1527 C ec57982_10032_1_172 (ec57982_10032_1_690 C) (ec57982_10032_1_1136 C) (ec57982_10032_1_1531 C)) (ec57982_10032_1_233 C))))))))) (ec57982_10032_1_3338 C m ec57982_10032_1_1723 ec57982_10032_1_1746 Bool.false Bool.false (ec57982_10032_1_3307 C m ec57982_10032_1_1717 Bool.false (nat_lit 39321599) (ec57982_10032_1_2912 C m (ec57982_10032_1_146
    (ec57982_10032_1_3372 C m) (ec57982_10032_1_3314 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_3389 C m) (ec57982_10032_1_3372 C m) ((ec57982_10032_1_1972 C m).1 (ec57982_10032_1_2381 C threshold m genericMarker)) (ec57982_10032_1_3401 C m h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m) (Nat.add ec57982_10032_1_886 ec57982_10032_1_1584) (ec57982_10032_1_3372 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec57982_10032_1_3314 C m)) ec57982_10032_1_629 (Nat.mul (nat_lit 2) ec57982_10032_1_699) (ec57982_10032_1_3306 C m) (ec57982_10032_1_2491 C m (ec57982_10032_1_3314 C m) ec57982_10032_1_699 (nat_lit 2) (ec57982_10032_1_3395 C m ec57982_10032_1_210 (ec57982_10032_1_3314 C m) (ec57982_10032_1_2391 C m) (ec57982_10032_1_2486 C m))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec57982_10032_1_2492 C m ec57982_10032_1_886 ec57982_10032_1_1584 Bool.true Bool.true (ec57982_10032_1_2494 C m (ec57982_10032_1_3389 C m) (ec57982_10032_1_3372 C m) ec57982_10032_1_445 ec57982_10032_1_629 (ec57982_10032_1_3395 C m (nat_lit 1) (ec57982_10032_1_3389 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec57982_10032_1_2749 C m)) (ec57982_10032_1_3306 C m) (ec57982_10032_1_3401 C m h)) (ec57982_10032_1_2988 C threshold m genericMarker)))))) (ec57982_10032_1_3307 C m ec57982_10032_1_1742 Bool.false
    (nat_lit 78643199) (ec57982_10032_1_3340 C m (ec57982_10032_1_3292 C m) (ec57982_10032_1_2020 C m ec57982_10032_1_835) ec57982_10032_1_1499 ec57982_10032_1_1583 (ec57982_10032_1_3365 C m ec57982_10032_1_1018 (ec57982_10032_1_3292 C m) (ec57982_10032_1_2668 C m) (ec57982_10032_1_2680 C m)) (ec57982_10032_1_3354 C m (ec57982_10032_1_3336 C m) ec57982_10032_1_835 ec57982_10032_1_1198 ec57982_10032_1_1214 (ec57982_10032_1_3349 C m ec57982_10032_1_95 (ec57982_10032_1_3336 C m) ec57982_10032_1_1190 (ec57982_10032_1_3350 C m)) (ec57982_10032_1_2694 C m (nat_lit 7) (ec57982_10032_1_2889 C m))) (ec57982_10032_1_99 (nat_lit 7) (ec57982_10032_1_3381 C m) (ec57982_10032_1_3339 C m) (ec57982_10032_1_3404 C threshold m genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m) (Nat.add ec57982_10032_1_1802 ec57982_10032_1_1848) (ec57982_10032_1_3381 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec57982_10032_1_3339 C m)) ec57982_10032_1_1144 (Nat.mul (nat_lit 128) ec57982_10032_1_992) (ec57982_10032_1_3396 C m) (ec57982_10032_1_3391 C m (ec57982_10032_1_3339 C m) ec57982_10032_1_992 (nat_lit 128) (ec57982_10032_1_3398 C m ec57982_10032_1_332 (ec57982_10032_1_3339 C m) (ec57982_10032_1_3300 C m) (ec57982_10032_1_3361 C m))) (nat_lit 14) (@Eq.refl Bool Bool.true) Bool.true (ec57982_10032_1_3387 C m ec57982_10032_1_1802 ec57982_10032_1_1848 Bool.true Bool.true (ec57982_10032_1_3387 C m ec57982_10032_1_1672 ec57982_10032_1_1693 Bool.true Bool.false
    (ec57982_10032_1_3387 C m ec57982_10032_1_968 ec57982_10032_1_1560 Bool.true Bool.false (ec57982_10032_1_3357 C m ec57982_10032_1_871 Bool.true (nat_lit 4332790137498830958388838399) (ec57982_10032_1_3393 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_821 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2562 C m)) (ec57982_10032_1_3346 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57982_10032_1_3357 C m ec57982_10032_1_1535 Bool.false (nat_lit 31) (ec57982_10032_1_3333 C m (ec57982_10032_1_1941 m) (ec57982_10032_1_1939 m) ec57982_10032_1_1160 ec57982_10032_1_1085 (ec57982_10032_1_3398 C m ec57982_10032_1_693 (ec57982_10032_1_1941 m) (ec57982_10032_1_3325 C m) (ec57982_10032_1_3375 C m)) (ec57982_10032_1_3313 C m (ec57982_10032_1_1893 m) ec57982_10032_1_1040 (nat_lit 100) (ec57982_10032_1_3392 C m)) (ec57982_10032_1_2033 m)))) (ec57982_10032_1_3387 C m ec57982_10032_1_1358 ec57982_10032_1_1470 Bool.false Bool.false (ec57982_10032_1_3357 C m ec57982_10032_1_1321 Bool.false (nat_lit 31) (ec57982_10032_1_3333 C m (ec57982_10032_1_3345 C m) (ec57982_10032_1_3310 C m) ec57982_10032_1_785 ec57982_10032_1_944 (ec57982_10032_1_3398 C m (nat_lit 1) (ec57982_10032_1_3345 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17331160549995323849527321472)) (ec57982_10032_1_3304 C m)) (ec57982_10032_1_3313 C m (ec57982_10032_1_3311 C m) ec57982_10032_1_903 (nat_lit 60) (ec57982_10032_1_3330 C m ec57982_10032_1_128
    (ec57982_10032_1_3311 C m) (ec57982_10032_1_3322 C m) (ec57982_10032_1_3308 C m))) (ec57982_10032_1_3324 C m))) (ec57982_10032_1_3357 C m ec57982_10032_1_1415 Bool.false (nat_lit 1919) (ec57982_10032_1_3333 C m (ec57982_10032_1_3343 C m) (ec57982_10032_1_3339 C m) ec57982_10032_1_945 ec57982_10032_1_1003 (ec57982_10032_1_3398 C m ec57982_10032_1_203 (ec57982_10032_1_3343 C m) (ec57982_10032_1_3337 C m) (ec57982_10032_1_3366 C m)) (ec57982_10032_1_3330 C m ec57982_10032_1_332 (ec57982_10032_1_3339 C m) (ec57982_10032_1_3300 C m) (ec57982_10032_1_3361 C m)) (ec57982_10032_1_3358 C m))))) (ec57982_10032_1_3387 C m ec57982_10032_1_1785 ec57982_10032_1_1809 Bool.true Bool.true (ec57982_10032_1_3387 C m ec57982_10032_1_1652 ec57982_10032_1_1621 Bool.true Bool.false (ec57982_10032_1_3357 C m ec57982_10032_1_1643 Bool.true (nat_lit 3583) (ec57982_10032_1_3393 C m (ec57982_10032_1_1987 m) (ec57982_10032_1_1923 m) ec57982_10032_1_1149 ec57982_10032_1_1439 (ec57982_10032_1_3391 C m (ec57982_10032_1_1918 m) ec57982_10032_1_1095 (nat_lit 65536) (ec57982_10032_1_3398 C m ec57982_10032_1_552 (ec57982_10032_1_1918 m) (ec57982_10032_1_3371 C m) (ec57982_10032_1_3334 C m))) (ec57982_10032_1_3331 C m ec57982_10032_1_282 ec57982_10032_1_1040 ec57982_10032_1_902 (ec57982_10032_1_3392 C m) (ec57982_10032_1_3313 C m ec57982_10032_1_151 ec57982_10032_1_821 (nat_lit 1048576) (ec57982_10032_1_3346 C m))) (ec57982_10032_1_2415 C threshold m genericMarker))) (ec57982_10032_1_3357 C m ec57982_10032_1_1606 Bool.false
    (nat_lit 1919) (ec57982_10032_1_3333 C m (ec57982_10032_1_3311 C m) (ec57982_10032_1_3374 C m) ec57982_10032_1_889 ec57982_10032_1_1458 (ec57982_10032_1_3398 C m ec57982_10032_1_128 (ec57982_10032_1_3311 C m) (ec57982_10032_1_3322 C m) (ec57982_10032_1_3308 C m)) (ec57982_10032_1_3331 C m (ec57982_10032_1_3343 C m) ec57982_10032_1_1040 ec57982_10032_1_933 (ec57982_10032_1_3392 C m) (ec57982_10032_1_3330 C m ec57982_10032_1_203 (ec57982_10032_1_3343 C m) (ec57982_10032_1_3337 C m) (ec57982_10032_1_3366 C m))) (ec57982_10032_1_3407 C threshold m genericMarker)))) (ec57982_10032_1_3387 C m ec57982_10032_1_1660 ec57982_10032_1_1730 Bool.false Bool.true (ec57982_10032_1_3357 C m ec57982_10032_1_1650 Bool.false (nat_lit 31) (ec57982_10032_1_3333 C m (ec57982_10032_1_3381 C m) (ec57982_10032_1_3378 C m) ec57982_10032_1_1126 ec57982_10032_1_1445 (ec57982_10032_1_3398 C m ec57982_10032_1_659 (ec57982_10032_1_3381 C m) (ec57982_10032_1_2475 C m) (ec57982_10032_1_2731 C m)) (ec57982_10032_1_2582 C m (ec57982_10032_1_1941 m) (ec57982_10032_1_3345 C m) ec57982_10032_1_1168 ec57982_10032_1_778 (ec57982_10032_1_3330 C m ec57982_10032_1_693 (ec57982_10032_1_1941 m) (ec57982_10032_1_3325 C m) (ec57982_10032_1_3375 C m)) (ec57982_10032_1_3330 C m (nat_lit 1) (ec57982_10032_1_3345 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17331160549995323849527321472)) (ec57982_10032_1_3304 C m))) (ec57982_10032_1_3405 C threshold m genericMarker))) (ec57982_10032_1_3387 C m ec57982_10032_1_1485 ec57982_10032_1_1536 Bool.true Bool.true
    (ec57982_10032_1_3357 C m ec57982_10032_1_1452 Bool.true (nat_lit 234881023) (ec57982_10032_1_3393 C m ec57982_10032_1_247 (ec57982_10032_1_1918 m) ec57982_10032_1_880 ec57982_10032_1_1071 (ec57982_10032_1_3391 C m ec57982_10032_1_151 ec57982_10032_1_831 (nat_lit 18446744073709551616) (ec57982_10032_1_3398 C m ec57982_10032_1_27 ec57982_10032_1_151 (ec57982_10032_1_2155 C m) (ec57982_10032_1_2814 C m))) (ec57982_10032_1_3330 C m ec57982_10032_1_552 (ec57982_10032_1_1918 m) (ec57982_10032_1_3371 C m) (ec57982_10032_1_3334 C m)) (ec57982_10032_1_3402 C threshold m genericMarker))) (ec57982_10032_1_3357 C m ec57982_10032_1_1519 Bool.true (nat_lit 16) (ec57982_10032_1_3393 C m (ec57982_10032_1_1940 m) (ec57982_10032_1_3381 C m) ec57982_10032_1_1080 ec57982_10032_1_1144 (ec57982_10032_1_3391 C m (ec57982_10032_1_1893 m) ec57982_10032_1_1033 (nat_lit 512) (ec57982_10032_1_3398 C m ec57982_10032_1_490 (ec57982_10032_1_1893 m) (ec57982_10032_1_2419 C m) (ec57982_10032_1_2772 C m))) (ec57982_10032_1_3396 C m) (ec57982_10032_1_3409 C threshold m genericMarker h_1)))))))))))))))) (@Eq.refl Bool Bool.true)) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec57982_10032_1_3267 C m) (ec57982_10032_1_3222 C m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m) (Nat.add ec57982_10032_1_1787 ec57982_10032_1_1827) (ec57982_10032_1_3421 C m ec57982_10032_1_1787 ec57982_10032_1_1827 Bool.true Bool.true
    (ec57982_10032_1_3421 C m ec57982_10032_1_1523 ec57982_10032_1_1708 Bool.true Bool.false (ec57982_10032_1_2476 C m ec57982_10032_1_865 Bool.true Bool.true (ec57982_10032_1_2842 C m) (ec57982_10032_1_2802 C m)) (ec57982_10032_1_3421 C m ec57982_10032_1_1515 ec57982_10032_1_1354 Bool.false Bool.false (ec57982_10032_1_2775 C m) (ec57982_10032_1_2829 C m))) (ec57982_10032_1_3421 C m ec57982_10032_1_1758 ec57982_10032_1_1731 Bool.false Bool.true (ec57982_10032_1_3421 C m ec57982_10032_1_1631 ec57982_10032_1_1486 Bool.false Bool.false (ec57982_10032_1_2844 C m) (ec57982_10032_1_2818 C m)) (ec57982_10032_1_3421 C m ec57982_10032_1_1383 ec57982_10032_1_1595 Bool.true Bool.false (ec57982_10032_1_2869 C threshold m genericMarker) (ec57982_10032_1_2472 C m ec57982_10032_1_1580 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2465 C m) (ec57982_10032_1_3171 C m) (ec57982_10032_1_2032 C m) ec57982_10032_1_1047 ec57982_10032_1_1296 (ec57982_10032_1_2733 C m) (ec57982_10032_1_2832 C m) (ec57982_10032_1_2443 C threshold m genericMarker (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m) (Nat.add ec57982_10032_1_1836 ec57982_10032_1_1847) (ec57982_10032_1_3417 C m) (ec57982_10032_1_1959 C m) ec57982_10032_1_960 (Nat.mul (nat_lit 2) ec57982_10032_1_1209) (ec57982_10032_1_3431 C m) (ec57982_10032_1_3429 C m (ec57982_10032_1_3441 C m) ec57982_10032_1_1209 (nat_lit 2)
    (ec57982_10032_1_3415 C m ec57982_10032_1_704 (ec57982_10032_1_3441 C m) (ec57982_10032_1_3420 C m) (ec57982_10032_1_3434 C m))) (nat_lit 24) (@Eq.refl Bool Bool.true) Bool.true (ec57982_10032_1_3437 C m ec57982_10032_1_1836 ec57982_10032_1_1847 Bool.true Bool.true (ec57982_10032_1_3437 C m ec57982_10032_1_1604 ec57982_10032_1_1818 Bool.true Bool.true (ec57982_10032_1_3437 C m ec57982_10032_1_966 ec57982_10032_1_1400 Bool.true Bool.true (ec57982_10032_1_3423 C m ec57982_10032_1_881 Bool.true (nat_lit 771778243241979264999795720191) (ec57982_10032_1_3440 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_819 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_3422 C m)) (ec57982_10032_1_3432 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57982_10032_1_3423 C m ec57982_10032_1_1362 Bool.true (nat_lit 2928672767) (ec57982_10032_1_3440 C m ec57982_10032_1_254 ec57982_10032_1_838 ec57982_10032_1_873 ec57982_10032_1_955 (ec57982_10032_1_3413 C m (nat_lit 69) (ec57982_10032_1_3438 C m)) (ec57982_10032_1_3412 C m ec57982_10032_1_802 ec57982_10032_1_900 (nat_lit 100) (ec57982_10032_1_3435 C m ec57982_10032_1_32 ec57982_10032_1_802 ec57982_10032_1_428 (ec57982_10032_1_2846 C m))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))) (ec57982_10032_1_3437 C m ec57982_10032_1_1466 ec57982_10032_1_1790 Bool.true Bool.false (ec57982_10032_1_3423 C m ec57982_10032_1_1438 Bool.true (nat_lit 49)
    (ec57982_10032_1_3440 C m (ec57982_10032_1_3417 C m) (ec57982_10032_1_3430 C m) ec57982_10032_1_959 ec57982_10032_1_979 (ec57982_10032_1_3415 C m ec57982_10032_1_93 (ec57982_10032_1_3417 C m) ec57982_10032_1_1191 (ec57982_10032_1_2841 C m)) (ec57982_10032_1_3435 C m ec57982_10032_1_177 (ec57982_10032_1_3430 C m) (ec57982_10032_1_3418 C m) (ec57982_10032_1_3433 C m)) (ec57982_10032_1_3291 C m h))) (ec57982_10032_1_3437 C m ec57982_10032_1_1694 ec57982_10032_1_1576 Bool.false Bool.false (ec57982_10032_1_3423 C m ec57982_10032_1_1687 Bool.false (nat_lit 49) (ec57982_10032_1_3416 C m (ec57982_10032_1_3430 C m) (ec57982_10032_1_2268 C m) ec57982_10032_1_974 ec57982_10032_1_1589 (ec57982_10032_1_3415 C m ec57982_10032_1_177 (ec57982_10032_1_3430 C m) (ec57982_10032_1_3418 C m) (ec57982_10032_1_3433 C m)) (ec57982_10032_1_3424 C m (ec57982_10032_1_3441 C m) (ec57982_10032_1_3426 C m) ec57982_10032_1_1216 ec57982_10032_1_1244 (ec57982_10032_1_3435 C m ec57982_10032_1_704 (ec57982_10032_1_3441 C m) (ec57982_10032_1_3420 C m) (ec57982_10032_1_3434 C m)) (ec57982_10032_1_3435 C m ec57982_10032_1_746 (ec57982_10032_1_3426 C m) (ec57982_10032_1_3428 C m) (ec57982_10032_1_3411 C m))) (ec57982_10032_1_2257 C m))) (ec57982_10032_1_3423 C m ec57982_10032_1_1566 Bool.false (nat_lit 49) (ec57982_10032_1_3416 C m (ec57982_10032_1_3426 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec57982_10032_1_3419 C m)) ec57982_10032_1_1237 ec57982_10032_1_1098 (ec57982_10032_1_3415 C m ec57982_10032_1_746
    (ec57982_10032_1_3426 C m) (ec57982_10032_1_3428 C m) (ec57982_10032_1_3411 C m)) (ec57982_10032_1_3412 C m (ec57982_10032_1_3419 C m) ec57982_10032_1_1042 (nat_lit 10000) (ec57982_10032_1_3414 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec57982_10032_1_3426 C m) (ec57982_10032_1_3419 C m) Bool.false (nat_lit 10000) (nat_lit 0) (ec57982_10032_1_2264 C m))))))) (ec57982_10032_1_3437 C m ec57982_10032_1_1781 ec57982_10032_1_1807 Bool.true Bool.true (ec57982_10032_1_3437 C m ec57982_10032_1_1573 ec57982_10032_1_1663 Bool.false Bool.true (ec57982_10032_1_3423 C m ec57982_10032_1_1564 Bool.false (nat_lit 20919091199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_3422 C m) (ec57982_10032_1_3167 C m) (ec57982_10032_1_3427 C m) ec57982_10032_1_1211 ec57982_10032_1_1131 (ec57982_10032_1_3429 C m (ec57982_10032_1_3436 C m) ec57982_10032_1_1165 (nat_lit 2) (ec57982_10032_1_3415 C m ec57982_10032_1_653 (ec57982_10032_1_3436 C m) (ec57982_10032_1_2541 C m) (ec57982_10032_1_2778 C m))) (ec57982_10032_1_3435 C m ec57982_10032_1_620 (ec57982_10032_1_3427 C m) (ec57982_10032_1_3439 C m) (ec57982_10032_1_3425 C m)) (ec57982_10032_1_3279 C m))) (ec57982_10032_1_3423 C m ec57982_10032_1_1648 Bool.true (nat_lit 319199) (ec57982_10032_1_3440 C m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec57982_10032_1_3427 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_3419 C m) ec57982_10032_1_282) ec57982_10032_1_1184 ec57982_10032_1_1427
    (ec57982_10032_1_3429 C m (ec57982_10032_1_3427 C m) ec57982_10032_1_1129 (nat_lit 65536) (ec57982_10032_1_3415 C m ec57982_10032_1_620 (ec57982_10032_1_3427 C m) (ec57982_10032_1_3439 C m) (ec57982_10032_1_3425 C m))) (ec57982_10032_1_3424 C m (ec57982_10032_1_3419 C m) ec57982_10032_1_282 ec57982_10032_1_1042 ec57982_10032_1_866 (ec57982_10032_1_3414 C m) (ec57982_10032_1_3412 C m ec57982_10032_1_151 ec57982_10032_1_819 (nat_lit 1048576) (ec57982_10032_1_3432 C m))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec57982_10032_1_3419 C m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec57982_10032_1_2132 C m) ec57982_10032_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)))) (ec57982_10032_1_3437 C m ec57982_10032_1_1482 ec57982_10032_1_1773 Bool.true Bool.true (ec57982_10032_1_3423 C m ec57982_10032_1_1446 Bool.true (nat_lit 41838182399) (ec57982_10032_1_3440 C m ec57982_10032_1_247 (ec57982_10032_1_1918 m) ec57982_10032_1_872 ec57982_10032_1_1083 (ec57982_10032_1_3413 C m (nat_lit 18446744073709551616) (ec57982_10032_1_3438 C m)) (ec57982_10032_1_3435 C m ec57982_10032_1_473 (ec57982_10032_1_1918 m) (ec57982_10032_1_2450 C m) (ec57982_10032_1_2812 C m)) (ec57982_10032_1_3289 C threshold m genericMarker))) (ec57982_10032_1_3041 C threshold m genericMarker (ec57982_10032_1_3423 C m ec57982_10032_1_1478 Bool.true (nat_lit 24) (ec57982_10032_1_3440 C m (ec57982_10032_1_3267 C m) (ec57982_10032_1_3417 C m) ec57982_10032_1_1105 ec57982_10032_1_960
    (ec57982_10032_1_3429 C m (ec57982_10032_1_3419 C m) ec57982_10032_1_1021 (nat_lit 32768) (ec57982_10032_1_3415 C m ec57982_10032_1_361 (ec57982_10032_1_3419 C m) (ec57982_10032_1_2332 C m) (ec57982_10032_1_2827 C m))) (ec57982_10032_1_3431 C m) h_1))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_3443 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @Classical.byContradiction (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_3442 C threshold m genericMarker)

private theorem ec57982_10032_1_3444 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m) → And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @And.intro (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)) (ec57982_10032_1_3443 C threshold m genericMarker)

private theorem ec57982_10032_1_3445_q846_oai :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3444 C threshold m genericMarker (ec57982_10032_1_3145 C threshold m genericMarker)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/-! ## Production of localized seeds -/
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.ec57982_10032_1_3445_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.ec57982_10032_1_3445_q846_oai
