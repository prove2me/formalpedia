-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.low_polylog_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:57:44.40807+00:00
-- url     : https://prove2.me/submissions/423e8321-d19f-444b-9517-6ce28e9895b0

import Lean
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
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
import Mathlib.Data.List.Nodup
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_20.hex_e2.Def_OAIQ846ER022
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section
variable (P : Prop) (a b : ℝ)

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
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

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

Asymptotic estimates here use the `scl` tactic from OAI.NumberTheory.Transcendence.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

variable {sa : ScaleParams}

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

private theorem ec81416_5232_1_50 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec81416_5232_1_78 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec81416_5232_1_104 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec81416_5232_1_78 (nat_lit 1)

private theorem ec81416_5232_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec81416_5232_1_147) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516699086852) ec81416_5232_1_147

private theorem ec81416_5232_1_191 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec81416_5232_1_147) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516699086852) ec81416_5232_1_147

private theorem ec81416_5232_1_204 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec81416_5232_1_147) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516699086852) ec81416_5232_1_147

private theorem ec81416_5232_1_205 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec81416_5232_1_147) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516699086852) ec81416_5232_1_147

private theorem ec81416_5232_1_213 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) ec81416_5232_1_147), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 s ec81416_5232_1_147 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516699086852) ec81416_5232_1_147

private theorem ec81416_5232_1_219 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec81416_5232_1_179 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec81416_5232_1_179 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_5232_1_179

private theorem ec81416_5232_1_237 :
    ∀ (D : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_48 D))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_48 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_48 D)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules D).1

private theorem ec81416_5232_1_324 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec81416_5232_1_108) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec81416_5232_1_108)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec81416_5232_1_108) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec81416_5232_1_50 (nat_lit 64) (nat_lit 0) ec81416_5232_1_108

private theorem ec81416_5232_1_327 :
    @LE.le Real Real.instLE ec81416_5232_1_163 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec81416_5232_1_163 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec81416_5232_1_331 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_163 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_5232_1_163 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec81416_5232_1_651 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596 ec81416_5232_1_83 ec81416_5232_1_596 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596

private theorem ec81416_5232_1_654 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596

private theorem ec81416_5232_1_655 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600 ec81416_5232_1_77 ec81416_5232_1_600 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600

private theorem ec81416_5232_1_656 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600

private theorem ec81416_5232_1_657 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600

private theorem ec81416_5232_1_658 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596

private theorem ec81416_5232_1_665 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_5232_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_5232_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_5232_1_652

private theorem ec81416_5232_1_669 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_5232_1_652 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_5232_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_5232_1_652

private theorem ec81416_5232_1_712 :
    ∀ (D J : Nat) (c x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_5232_1_709 D J c) → @LE.le Real Real.instLE y (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec81416_5232_1_709 D J c)

private theorem ec81416_5232_1_722 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE (ec81416_5232_1_709 D J c) (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec81416_5232_1_709 D J c)

private theorem ec81416_5232_1_726 :
    ∀ (D J : Nat) (c x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_5232_1_709 D J c) → @LE.le Real Real.instLE x (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec81416_5232_1_709 D J c)

private theorem ec81416_5232_1_727 :
    ∀ (D J : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_5232_1_709 D J c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_5232_1_709 D J c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec81416_5232_1_709 D J c)

private theorem ec81416_5232_1_728 :
    ∀ (D J : Nat) (c c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_709 D J c) → @LT.lt Real Real.instLT (ec81416_5232_1_709 D J c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_709 D J c)

private theorem ec81416_5232_1_729 :
    ∀ (D J : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_5232_1_709 D J c) n x → @LT.lt Real Real.instLT (ec81416_5232_1_709 D J c) x :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec81416_5232_1_709 D J c)

private theorem ec81416_5232_1_734 :
    ∀ (D J : Nat) (c x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_5232_1_709 D J c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_5232_1_709 D J c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_5232_1_709 D J c)) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec81416_5232_1_709 D J c) (nat_lit 1048576)

private theorem ec81416_5232_1_763 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695

private theorem ec81416_5232_1_766 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695

private theorem ec81416_5232_1_772 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695

private theorem ec81416_5232_1_774 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695 ec81416_5232_1_131 ec81416_5232_1_695 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695

private theorem ec81416_5232_1_777 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_5232_1_767 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_5232_1_767 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_5232_1_767

private theorem ec81416_5232_1_778 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_5232_1_767 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_5232_1_767 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_5232_1_767

private theorem ec81416_5232_1_838 :
    ∀ (D J : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_67 d) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c)

private theorem ec81416_5232_1_839 :
    ∀ (D J : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_67 d) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c)

private theorem ec81416_5232_1_843 :
    ∀ (D J : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c) ec81416_5232_1_67 (ec81416_5232_1_811 D J c) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c)

private theorem ec81416_5232_1_902 :
    ∀ (D J : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) d t :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c)

private theorem ec81416_5232_1_903 :
    ∀ (D J : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c)

private theorem ec81416_5232_1_905 :
    ∀ (D J : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_135 d) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c)

private theorem ec81416_5232_1_906 :
    ∀ (D J : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_135 d) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c)

private theorem ec81416_5232_1_910 :
    ∀ (D J : Nat) (c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_901 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_901 D J c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_901 D J c) (Nat.add k l) Bool.false :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_901 D J c)

private theorem ec81416_5232_1_911 :
    ∀ (D J : Nat) (c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_901 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_901 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_901 D J c)

private theorem ec81416_5232_1_963 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600 ec81416_5232_1_28 ec81416_5232_1_285 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600 ec81416_5232_1_28 ec81416_5232_1_455 ec81416_5232_1_285 ec81416_5232_1_655

private theorem ec81416_5232_1_964 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596 ec81416_5232_1_45 ec81416_5232_1_261 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596 ec81416_5232_1_45 ec81416_5232_1_455 ec81416_5232_1_261 ec81416_5232_1_651

private theorem ec81416_5232_1_1006 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE (ec81416_5232_1_450 D J c) (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_712 D J c ec81416_5232_1_520 (ec81416_5232_1_450 D J c) (ec81416_5232_1_722 D J c)

private theorem ec81416_5232_1_1007 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE ec81416_5232_1_520 (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_726 D J c ec81416_5232_1_520 (ec81416_5232_1_450 D J c) (ec81416_5232_1_722 D J c)

private theorem ec81416_5232_1_1020 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695 ec81416_5232_1_66 ec81416_5232_1_593 :=
  ec81416_5232_1_766 ec81416_5232_1_66 ec81416_5232_1_51 ec81416_5232_1_593 ec81416_5232_1_774

private theorem ec81416_5232_1_1044 :
    ∀ (D J : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c) ec81416_5232_1_8 ec81416_5232_1_253 :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c) ec81416_5232_1_8 (ec81416_5232_1_709 D J c) ec81416_5232_1_253 (ec81416_5232_1_843 D J c)

private theorem ec81416_5232_1_1051 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE (ec81416_5232_1_329 D c) (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_712 D J c (ec81416_5232_1_90 J) (ec81416_5232_1_329 D c) (ec81416_5232_1_1006 D J c)

private theorem ec81416_5232_1_1061 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695 ec81416_5232_1_25 ec81416_5232_1_258 :=
  ec81416_5232_1_766 ec81416_5232_1_25 ec81416_5232_1_455 ec81416_5232_1_258 ec81416_5232_1_1020

private theorem ec81416_5232_1_1069 :
    ∀ (D J : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) ec81416_5232_1_55 ec81416_5232_1_575 :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_902 D J c ec81416_5232_1_55 (ec81416_5232_1_709 D J c) ec81416_5232_1_575 (ec81416_5232_1_903 D J c)

private theorem ec81416_5232_1_1079 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_5232_1_26 c))) (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ (ec81416_5232_1_734 D J c (ec81416_5232_1_26 c) (ec81416_5232_1_726 D J c (ec81416_5232_1_58 c) (ec81416_5232_1_95 D) (ec81416_5232_1_1051 D J c))).2

private theorem ec81416_5232_1_1080 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_5232_1_48 D)) (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ (ec81416_5232_1_734 D J c (ec81416_5232_1_48 D) (ec81416_5232_1_712 D J c (ec81416_5232_1_58 c) (ec81416_5232_1_95 D) (ec81416_5232_1_1051 D J c))).1

private theorem ec81416_5232_1_1090 :
    ∀ (D J : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) ec81416_5232_1_46 ec81416_5232_1_266 :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_902 D J c ec81416_5232_1_46 ec81416_5232_1_441 ec81416_5232_1_266 (ec81416_5232_1_1069 D J c)

private theorem ec81416_5232_1_1110 :
    @LT.lt Real Real.instLT ec81416_5232_1_465 ec81416_5232_1_176 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec81416_5232_1_83 ec81416_5232_1_596 (Nat.add ec81416_5232_1_316 ec81416_5232_1_210) ec81416_5232_1_465 ec81416_5232_1_176 (Nat.mul (nat_lit 10) ec81416_5232_1_209) (Nat.mul (nat_lit 7) ec81416_5232_1_142) (ec81416_5232_1_669 ec81416_5232_1_455 ec81416_5232_1_209 (nat_lit 10) (ec81416_5232_1_658 ec81416_5232_1_45 ec81416_5232_1_455 ec81416_5232_1_261 ec81416_5232_1_651)) (ec81416_5232_1_665 ec81416_5232_1_108 ec81416_5232_1_142 (nat_lit 7) (ec81416_5232_1_654 (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_5232_1_964)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_5232_1_652 ec81416_5232_1_470 ec81416_5232_1_154 ec81416_5232_1_316 ec81416_5232_1_210 (ec81416_5232_1_665 ec81416_5232_1_455 ec81416_5232_1_217 (nat_lit 100) (ec81416_5232_1_654 ec81416_5232_1_45 ec81416_5232_1_455 ec81416_5232_1_261 ec81416_5232_1_651)) (ec81416_5232_1_669 ec81416_5232_1_108 ec81416_5232_1_145 (nat_lit 70) (ec81416_5232_1_658 (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_5232_1_964)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec81416_5232_1_1115 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_709 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec81416_5232_1_67 (ec81416_5232_1_811 D J c) (Nat.add ec81416_5232_1_333 ec81416_5232_1_443) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_709 D J c) (nat_lit 0) (ec81416_5232_1_96 ec81416_5232_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_5232_1_841 D J c)) (ec81416_5232_1_839 D J c ec81416_5232_1_8 (ec81416_5232_1_709 D J c) ec81416_5232_1_253 (ec81416_5232_1_843 D J c)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_841 D J c) ec81416_5232_1_333 ec81416_5232_1_443 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_841 D J c) ec81416_5232_1_197 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_841 D J c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_841 D J c)) (ec81416_5232_1_838 D J c (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_5232_1_1044 D J c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_841 D J c) ec81416_5232_1_151 (ec81416_5232_1_709 D J c) ec81416_5232_1_199 ec81416_5232_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_841 D J c) ec81416_5232_1_108 ec81416_5232_1_148 (nat_lit 1048576) (ec81416_5232_1_839 D J c (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_5232_1_1044 D J c))) (ec81416_5232_1_838 D J c ec81416_5232_1_8 (ec81416_5232_1_709 D J c) ec81416_5232_1_253 (ec81416_5232_1_843 D J c)) (ec81416_5232_1_734 D J c ec81416_5232_1_108 (ec81416_5232_1_726 D J c ec81416_5232_1_175 ec81416_5232_1_460 (ec81416_5232_1_1007 D J c))).1)))

private theorem ec81416_5232_1_1117 :
    ∀ (m y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LE.le Real Real.instLE m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false m

private theorem ec81416_5232_1_1125 :
    ∀ (D J : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) ec81416_5232_1_55 ec81416_5232_1_575 :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_1069 D J c

private theorem ec81416_5232_1_1127 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_5232_1_48 D)) (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_1080 D J c

private theorem ec81416_5232_1_1128 :
    ∀ (D J : Nat) (c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_901 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_901 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_911 D J c

private theorem ec81416_5232_1_1129 :
    ∀ (D J : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_5232_1_709 D J c) n x → @LT.lt Real Real.instLT (ec81416_5232_1_709 D J c) x :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_729 D J c

private theorem ec81416_5232_1_1130 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_5232_1_26 c))) (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_1079 D J c

private theorem ec81416_5232_1_1131 :
    ∀ (D J : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_709 D J c) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_1115 D J c

private theorem ec81416_5232_1_1133 :
    ∀ (D J : Nat) (c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_901 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_901 D J c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_901 D J c) (Nat.add k l) Bool.false :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_910 D J c

private theorem ec81416_5232_1_1134 :
    ∀ (D J : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_135 d) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_906 D J c

private theorem ec81416_5232_1_1135 :
    ∀ (D J : Nat) (c x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_5232_1_709 D J c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_5232_1_709 D J c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_5232_1_709 D J c)) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_734 D J c

private theorem ec81416_5232_1_1136 :
    ∀ (D J : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_135 d) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_905 D J c

private theorem ec81416_5232_1_1138 :
    ∀ (D J : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) ec81416_5232_1_46 ec81416_5232_1_266 :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_1090 D J c

private theorem ec81416_5232_1_1139 :
    ∀ (D J : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_5232_1_709 D J c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_5232_1_709 D J c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_727 D J c

private theorem ec81416_5232_1_1140 :
    ∀ (c k : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LE.le Real Real.instLE k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k))))))))))))) :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false c k

private theorem ec81416_5232_1_1141 :
    ∀ (D J : Nat) (c c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_709 D J c) → @LT.lt Real Real.instLT (ec81416_5232_1_709 D J c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_728 D J c

private theorem ec81416_5232_1_1143 :
    ∀ (D J : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) :=
  fun (D J : Nat) (c : Real) ↦ ec81416_5232_1_903 D J c

private theorem ec81416_5232_1_1146 :
    ∀ (J : Nat) (i : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i J)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i J)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast J) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i J) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) i → @LE.le Real Real.instLE i (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast J) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (J : Nat) (i : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false i J).2

private theorem ec81416_5232_1_1161 :
    ∀ (J : Nat) (i : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i J)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast J) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i)) :=
  fun (J : Nat) (i : Real) ↦ (ec81416_5232_1_1146 J i).2.1

private theorem ec81416_5232_1_1163 :
    ∀ (J : Nat) (i m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LE.le Real Real.instLE (ec81416_5232_1_1122 J i) m :=
  fun (J : Nat) (i m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe m (ec81416_5232_1_1122 J i) a

private theorem ec81416_5232_1_1167 :
    ∀ (i m : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1116 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LT.lt Real Real.instLT (ec81416_5232_1_1116 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1116 i) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_5232_1_1116 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1116 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LE.le Real Real.instLE (ec81416_5232_1_1116 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1116 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_5232_1_1116 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LE.le Real Real.instLE m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1116 i) → @LE.le Real Real.instLE (ec81416_5232_1_1116 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1116 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1116 i)))))))))))))) :=
  fun (i m : Real) ↦ ec81416_5232_1_1117 m (ec81416_5232_1_1116 i)

private theorem ec81416_5232_1_1171 :
    ∀ (J : Nat) (i m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1122 J i)) :=
  fun (J : Nat) (i m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false m (ec81416_5232_1_1122 J i) a

private theorem ec81416_5232_1_1178 :
    ∀ (D : Nat) (m : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1144 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1144 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast D) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1144 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1144 m) → @LE.le Real Real.instLE (ec81416_5232_1_1144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast D) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec81416_5232_1_1144 m) D

private theorem ec81416_5232_1_1180 :
    ∀ (i : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i ec81416_5232_1_59)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i ec81416_5232_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_5232_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) i → @LE.le Real Real.instLE i (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i ec81416_5232_1_59) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (i : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false i ec81416_5232_1_59 ((by decide +kernel))).2

private theorem ec81416_5232_1_1183 :
    ∀ (D : Nat) (m : Real), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast D) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1144 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1144 m) → @LE.le Real Real.instLE (ec81416_5232_1_1144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast D) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (D : Nat) (m : Real) ↦ (ec81416_5232_1_1178 D m).2.2

private theorem ec81416_5232_1_1187 :
    ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_5232_1_441 k) k Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec81416_5232_1_441 k Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec81416_5232_1_1188 :
    ∀ (D : Nat) (m : Real), And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1144 m) → @LE.le Real Real.instLE (ec81416_5232_1_1144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast D) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (D : Nat) (m : Real) ↦ (ec81416_5232_1_1183 D m).2

private theorem ec81416_5232_1_1189 :
    ∀ (m : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) m ec81416_5232_1_86)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_5232_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m)) :=
  fun (m : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false m ec81416_5232_1_86 ((by decide +kernel))).2.2.1

private theorem ec81416_5232_1_1190 :
    ∀ (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) k ec81416_5232_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_5232_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k)) :=
  fun (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false k ec81416_5232_1_59 ((by decide +kernel))).2.2.1

private theorem ec81416_5232_1_1191 :
    ∀ (i : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i ec81416_5232_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_5232_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i)) :=
  fun (i : Real) ↦ (ec81416_5232_1_1180 i).2.1

private theorem ec81416_5232_1_1200 :
    ∀ (J : Nat) (i : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_49 J) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1124 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_49 J) → @LE.le Real Real.instLE (ec81416_5232_1_1124 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_5232_1_49 J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1124 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_5232_1_49 J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_5232_1_1124 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_49 J) → @LE.le Real Real.instLE (ec81416_5232_1_49 J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1124 i) → @LE.le Real Real.instLE (ec81416_5232_1_1124 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_49 J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_49 J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i)))))))))) :=
  fun (J : Nat) (i : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)).2.2.2.2

private theorem ec81416_5232_1_1202 :
    ∀ (J : Nat) (i : Real), And (@LE.le Real Real.instLE (ec81416_5232_1_49 J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1124 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_5232_1_49 J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_5232_1_1124 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_49 J) → @LE.le Real Real.instLE (ec81416_5232_1_49 J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1124 i) → @LE.le Real Real.instLE (ec81416_5232_1_1124 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_49 J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_49 J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i)))))))) :=
  fun (J : Nat) (i : Real) ↦ (ec81416_5232_1_1200 J i).2.2

private theorem ec81416_5232_1_1205 :
    ∀ (D : Nat) (m : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LT.lt Real Real.instLT (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LE.le Real Real.instLE (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LE.le Real Real.instLE (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LE.le Real Real.instLE (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_48 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1166 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_48 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1166 m)))))))))))))) :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)

private theorem ec81416_5232_1_1213 :
    ∀ (D : Nat) (m : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1162 D m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LE.le Real Real.instLE (ec81416_5232_1_1162 D m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1162 D m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_5232_1_1162 D m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) m → @LE.le Real Real.instLE m (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1162 D m) → @LE.le Real Real.instLE (ec81416_5232_1_1162 D m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1162 D m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1162 D m)))))))))) :=
  fun (D : Nat) (m : Real) ↦ (ec81416_5232_1_1117 m (ec81416_5232_1_1162 D m)).2.2.2.2

private theorem ec81416_5232_1_1216 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i) ec81416_5232_1_147 (ec81416_5232_1_1212 i) :=
  fun (i : Real) ↦ ec81416_5232_1_213 (ec81416_5232_1_1212 i)

private theorem ec81416_5232_1_1220 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_70 d) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m)

private theorem ec81416_5232_1_1222 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_70 d) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m)

private theorem ec81416_5232_1_1223 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_147 d) :=
  fun (i : Real) ↦ ec81416_5232_1_205 (ec81416_5232_1_1212 i)

private theorem ec81416_5232_1_1225 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i) d t :=
  fun (i : Real) ↦ ec81416_5232_1_191 (ec81416_5232_1_1212 i)

private theorem ec81416_5232_1_1228 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_147 d) :=
  fun (i : Real) ↦ ec81416_5232_1_186 (ec81416_5232_1_1212 i)

private theorem ec81416_5232_1_1229 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m) ec81416_5232_1_70 (ec81416_5232_1_1194 m) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m)

private theorem ec81416_5232_1_1232 :
    ∀ (m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1227 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1227 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1227 m) (Nat.add k l) Bool.true :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1227 m)

private theorem ec81416_5232_1_1233 :
    ∀ (D : Nat) (m k : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec81416_5232_1_1182 D m) (ec81416_5232_1_1142 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1182 D m) (ec81416_5232_1_1142 k)) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec81416_5232_1_1182 D m) (ec81416_5232_1_1142 k)

private theorem ec81416_5232_1_1235 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1226 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1226 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1226 i)

private theorem ec81416_5232_1_1236 :
    ∀ (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1226 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1226 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1226 i) (Nat.add k l) Bool.true :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1226 i)

private theorem ec81416_5232_1_1237 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_114 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i)

private theorem ec81416_5232_1_1238 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_189 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i)

private theorem ec81416_5232_1_1241 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i)

private theorem ec81416_5232_1_1242 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_189 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i)

private theorem ec81416_5232_1_1243 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_113 d) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m)

private theorem ec81416_5232_1_1246 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i)

private theorem ec81416_5232_1_1247 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_114 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i)

private theorem ec81416_5232_1_1248 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i) ec81416_5232_1_189 (ec81416_5232_1_1210 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i)

private theorem ec81416_5232_1_1249 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m) ec81416_5232_1_113 (ec81416_5232_1_1209 m) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m)

private theorem ec81416_5232_1_1250 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_80 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k)

private theorem ec81416_5232_1_1252 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m) d t :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m)

private theorem ec81416_5232_1_1253 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_113 d) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m)

private theorem ec81416_5232_1_1254 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_80 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k)

private theorem ec81416_5232_1_1256 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i) ec81416_5232_1_114 (ec81416_5232_1_1207 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i)

private theorem ec81416_5232_1_1259 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k) ec81416_5232_1_80 (ec81416_5232_1_1214 k) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k)

private theorem ec81416_5232_1_1262 :
    ∀ (i : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1258 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1258 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1258 i)

private theorem ec81416_5232_1_1263 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1258 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1258 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1258 i)

private theorem ec81416_5232_1_1264 :
    ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1255 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1255 m)

private theorem ec81416_5232_1_1265 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1258 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1258 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1258 i)

private theorem ec81416_5232_1_1266 :
    ∀ (m : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1255 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1255 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1255 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1255 m)

private theorem ec81416_5232_1_1268 :
    ∀ (i : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1226 i) ec81416_5232_1_108 ec81416_5232_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1226 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_182) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1226 i) ec81416_5232_1_108 ec81416_5232_1_182

private theorem ec81416_5232_1_1269 :
    ∀ (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1258 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1258 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1258 i) (Nat.add k l) Bool.true :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1258 i)

private theorem ec81416_5232_1_1271 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1244 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1244 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1244 i)

private theorem ec81416_5232_1_1274 :
    ∀ (i : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1258 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1258 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1258 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1258 i)

private theorem ec81416_5232_1_1276 :
    ∀ (m y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1255 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1255 m) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1255 m) (Nat.add k l) Bool.false :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1255 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec81416_5232_1_1277 :
    ∀ (J : Nat) (i m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LE.le Real Real.instLE (ec81416_5232_1_1150 J i) (ec81416_5232_1_1121 m) :=
  fun (J : Nat) (i m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_5232_1_1121 m) (ec81416_5232_1_1150 J i) (ec81416_5232_1_1171 J i m a)

private theorem ec81416_5232_1_1278 :
    ∀ (D : Nat) (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_81 d) :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m)

private theorem ec81416_5232_1_1280 :
    ∀ (D : Nat) (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_81 d) :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m)

private theorem ec81416_5232_1_1285 :
    ∀ (D : Nat) (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m)

private theorem ec81416_5232_1_1287 :
    ∀ (J : Nat) (i : Real), @LE.le Real Real.instLE (ec81416_5232_1_1164 J i) (ec81416_5232_1_1150 J i) :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_5232_1_1150 J i) (ec81416_5232_1_1164 J i) (ec81416_5232_1_1161 J i)

private theorem ec81416_5232_1_1288 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_115 d) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m)

private theorem ec81416_5232_1_1289 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_115 d) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m)

private theorem ec81416_5232_1_1290 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_213 (ec81416_5232_1_1279 J i)

private theorem ec81416_5232_1_1291 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) d t :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_191 (ec81416_5232_1_1279 J i)

private theorem ec81416_5232_1_1292 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463040404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463040404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463040404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m) d t :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m)

private theorem ec81416_5232_1_1293 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785216064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785216064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785216064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_129 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k)

private theorem ec81416_5232_1_1294 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_147 d) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_205 (ec81416_5232_1_1279 J i)

private theorem ec81416_5232_1_1295 :
    ∀ (D : Nat) (m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1281 D m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1281 D m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1281 D m) (Nat.add k l) Bool.true :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1281 D m)

private theorem ec81416_5232_1_1296 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k) ec81416_5232_1_129 (ec81416_5232_1_1273 k) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k)

private theorem ec81416_5232_1_1297 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_147 d) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_186 (ec81416_5232_1_1279 J i)

private theorem ec81416_5232_1_1299 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785216064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785216064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785216064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k) d t :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k)

private theorem ec81416_5232_1_1300 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785216064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785216064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785216064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_129 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k)

private theorem ec81416_5232_1_1303 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m) ec81416_5232_1_115 (ec81416_5232_1_1272 m) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m)

private theorem ec81416_5232_1_1306 :
    ∀ (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1304 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1304 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1304 k)

private theorem ec81416_5232_1_1307 :
    ∀ (J : Nat) (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1301 J i) (Nat.add k l) Bool.true :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1301 J i)

private theorem ec81416_5232_1_1308 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m) ec81416_5232_1_61 (ec81416_5232_1_1275 m) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)

private theorem ec81416_5232_1_1309 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_61 d) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)

private theorem ec81416_5232_1_1310 :
    ∀ (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_61 d) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)

private theorem ec81416_5232_1_1311 :
    ∀ (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1304 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1304 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1304 k)

private theorem ec81416_5232_1_1312 :
    ∀ (J : Nat) (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1301 J i)

private theorem ec81416_5232_1_1314 :
    ∀ (m x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1302 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1302 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1302 m)

private theorem ec81416_5232_1_1315 :
    ∀ (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1304 k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1304 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1304 k)

private theorem ec81416_5232_1_1318 :
    ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1313 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1313 m)

private theorem ec81416_5232_1_1319 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892607992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892607992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892607992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_79 d) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k)

private theorem ec81416_5232_1_1321 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892607992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892607992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892607992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_79 d) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k)

private theorem ec81416_5232_1_1322 :
    ∀ (m : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1313 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1313 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1313 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1313 m)

private theorem ec81416_5232_1_1323 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k)

private theorem ec81416_5232_1_1324 :
    ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1313 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_5232_1_1313 m)

private theorem ec81416_5232_1_1325 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k) ec81416_5232_1_234 (ec81416_5232_1_1305 k) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k)

private theorem ec81416_5232_1_1327 :
    ∀ (J : Nat) (i : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) ec81416_5232_1_108 ec81416_5232_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_182) :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1301 J i) ec81416_5232_1_108 ec81416_5232_1_182

private theorem ec81416_5232_1_1328 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608120) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k) d t :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k)

private theorem ec81416_5232_1_1329 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_234 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k)

private theorem ec81416_5232_1_1330 :
    ∀ (D : Nat) (m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1317 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1317 D m k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1317 D m k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1317 D m k)

private theorem ec81416_5232_1_1331 :
    ∀ (D : Nat) (m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1317 D m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1317 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1317 D m k)

private theorem ec81416_5232_1_1333 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_234 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k)

private theorem ec81416_5232_1_1335 :
    ∀ (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1326 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1326 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1326 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1326 k)

private theorem ec81416_5232_1_1336 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_200 d) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k)

private theorem ec81416_5232_1_1337 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k)

private theorem ec81416_5232_1_1338 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ec81416_5232_1_744 D J c i :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ @id (ec81416_5232_1_744 D J c i) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Real ec81416_5232_1_4 (ec81416_5232_1_758 D J c) (ec81416_5232_1_801 D J c) i genericMarker.1.2.1.1.1.1)

private theorem ec81416_5232_1_1339 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) d t :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k)

private theorem ec81416_5232_1_1340 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_200 d) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k)

private theorem ec81416_5232_1_1341 :
    ∀ (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1326 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1326 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1326 k)

private theorem ec81416_5232_1_1342 :
    ∀ (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1326 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1326 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1326 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1326 k)

private theorem ec81416_5232_1_1343 :
    ∀ (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1326 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1326 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1326 k)

private theorem ec81416_5232_1_1344 :
    ∀ (D : Nat) (m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1334 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1334 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1334 D m k)

private theorem ec81416_5232_1_1345 :
    ∀ (D : Nat) (m k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1334 D m k)

private theorem ec81416_5232_1_1346 :
    ∀ (D : Nat) (m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1334 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1334 D m k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1334 D m k)

private theorem ec81416_5232_1_1348 :
    ∀ (D : Nat) (m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1334 D m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1334 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1334 D m k)

private theorem ec81416_5232_1_1349 :
    ∀ (D : Nat) (m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1334 D m k)

private theorem ec81416_5232_1_1351 :
    ∀ (i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) d t :=
  fun (i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m)

private theorem ec81416_5232_1_1352 :
    ∀ (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1326 k) ec81416_5232_1_108 ec81416_5232_1_275 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1326 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_275) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1326 k) ec81416_5232_1_108 ec81416_5232_1_275

private theorem ec81416_5232_1_1354 :
    ∀ (i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_180 d) :=
  fun (i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m)

private theorem ec81416_5232_1_1356 :
    ∀ (i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) :=
  fun (i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m)

private theorem ec81416_5232_1_1357 :
    ∀ (i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671406556917033389260812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033389260812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671406556917033389260812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_180 d) :=
  fun (i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m)

private theorem ec81416_5232_1_1359 :
    ∀ (i m : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1350 i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1350 i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1350 i m) (Nat.add k l) (Bool.or s t) :=
  fun (i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1350 i m)

private theorem ec81416_5232_1_1362 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_233 d) :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i)

private theorem ec81416_5232_1_1365 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) d t :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i)

private theorem ec81416_5232_1_1366 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i)

private theorem ec81416_5232_1_1367 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_5232_1_709 D J c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ ec81416_5232_1_1139 D J c (nat_lit 2) i (ec81416_5232_1_1338 D J c i genericMarker)

private theorem ec81416_5232_1_1368 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_233 d) :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i)

private theorem ec81416_5232_1_1369 :
    ∀ (J : Nat) (i : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1364 J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1364 J i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1364 J i) (Nat.add k l) (Bool.or s t) :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1364 J i)

private theorem ec81416_5232_1_1371 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m) ec81416_5232_1_1 ec81416_5232_1_272 :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m) ec81416_5232_1_1 (ec81416_5232_1_1154 m) ec81416_5232_1_272 (ec81416_5232_1_1229 m)

private theorem ec81416_5232_1_1375 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i) ec81416_5232_1_54 (ec81416_5232_1_1155 i) :=
  fun (i : Real) ↦ ec81416_5232_1_1225 i ec81416_5232_1_54 (ec81416_5232_1_1149 i) (ec81416_5232_1_1155 i) (ec81416_5232_1_1216 i)

private theorem ec81416_5232_1_1377 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_5232_1_709 D J c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i)) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ ec81416_5232_1_1139 D J c (nat_lit 1) (ec81416_5232_1_1124 i) (ec81416_5232_1_1367 D J c i genericMarker)

private theorem ec81416_5232_1_1378 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT (ec81416_5232_1_709 D J c) (ec81416_5232_1_1124 i) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ ec81416_5232_1_1129 D J c (nat_lit 2) (ec81416_5232_1_1124 i) (ec81416_5232_1_1367 D J c i genericMarker)

private theorem ec81416_5232_1_1380 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero i :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ ec81416_5232_1_1141 D J c i (ec81416_5232_1_1131 D J c) (ec81416_5232_1_1129 D J c (nat_lit 3) i (ec81416_5232_1_1338 D J c i genericMarker))

private theorem ec81416_5232_1_1381 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k) ec81416_5232_1_22 (ec81416_5232_1_1165 k) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k) ec81416_5232_1_22 (ec81416_5232_1_492 k) (ec81416_5232_1_1165 k) (ec81416_5232_1_1259 k)

private theorem ec81416_5232_1_1382 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i) ec81416_5232_1_144 ec81416_5232_1_730 :=
  fun (i : Real) ↦ ec81416_5232_1_1241 i ec81416_5232_1_144 (ec81416_5232_1_1172 i) ec81416_5232_1_730 (ec81416_5232_1_1248 i)

private theorem ec81416_5232_1_1383 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m) ec81416_5232_1_74 ec81416_5232_1_605 :=
  fun (m : Real) ↦ ec81416_5232_1_1252 m ec81416_5232_1_74 (ec81416_5232_1_1176 m) ec81416_5232_1_605 (ec81416_5232_1_1249 m)

private theorem ec81416_5232_1_1387 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608032) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608032) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_231 d) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k)

private theorem ec81416_5232_1_1388 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47160) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) d t :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)

private theorem ec81416_5232_1_1389 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i) ec81416_5232_1_68 (ec81416_5232_1_1169 i) :=
  fun (i : Real) ↦ ec81416_5232_1_1246 i ec81416_5232_1_68 (ec81416_5232_1_1124 i) (ec81416_5232_1_1169 i) (ec81416_5232_1_1256 i)

private theorem ec81416_5232_1_1390 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_215 d) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)

private theorem ec81416_5232_1_1391 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)

private theorem ec81416_5232_1_1392 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608032) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608032) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_231 d) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k)

private theorem ec81416_5232_1_1393 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_215 d) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)

private theorem ec81416_5232_1_1394 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k)

private theorem ec81416_5232_1_1395 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96714065569170333892608032) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96714065569170333892608032) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96714065569170333892608032) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) d t :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k)

private theorem ec81416_5232_1_1397 :
    ∀ (D : Nat) (m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1386 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1386 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1386 D m k)

private theorem ec81416_5232_1_1398 :
    ∀ (D : Nat) (m k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1396 D m k)

private theorem ec81416_5232_1_1399 :
    ∀ (D : Nat) (m k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1386 D m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1386 D m k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1386 D m k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1386 D m k)

private theorem ec81416_5232_1_1400 :
    ∀ (D : Nat) (m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1396 D m k)

private theorem ec81416_5232_1_1401 :
    ∀ (D : Nat) (m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1386 D m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1386 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1386 D m k)

private theorem ec81416_5232_1_1402 :
    ∀ (D : Nat) (m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1396 D m k)

private theorem ec81416_5232_1_1403 :
    ∀ (D : Nat) (m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1396 D m k)

private theorem ec81416_5232_1_1404 :
    ∀ (D : Nat) (m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1396 D m k)

private theorem ec81416_5232_1_1405 :
    ∀ (D : Nat) (m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1386 D m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1386 D m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1386 D m k)

private theorem ec81416_5232_1_1407 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i J) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ (ec81416_5232_1_1146 J i).1 (ec81416_5232_1_1380 D J c i genericMarker)

private theorem ec81416_5232_1_1408 :
    ∀ (D : Nat) (m k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) ec81416_5232_1_108 ec81416_5232_1_298 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_298) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1403 D m k ec81416_5232_1_108 ec81416_5232_1_298

private theorem ec81416_5232_1_1412 :
    ∀ (D : Nat) (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) ec81416_5232_1_29 ec81416_5232_1_274 :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) ec81416_5232_1_29 (ec81416_5232_1_1206 D m) ec81416_5232_1_274 (ec81416_5232_1_1285 D m)

private theorem ec81416_5232_1_1413 :
    ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_70 (nat_lit 1)) :=
  fun (m : Real) ↦ ec81416_5232_1_1220 m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669463040004)) (ec81416_5232_1_1371 m)

private theorem ec81416_5232_1_1414 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1124 i) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ ec81416_5232_1_1141 D J c (ec81416_5232_1_1124 i) (ec81416_5232_1_1131 D J c) (ec81416_5232_1_1378 D J c i genericMarker)

private theorem ec81416_5232_1_1417 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m) ec81416_5232_1_56 (ec81416_5232_1_1195 m) :=
  fun (m : Real) ↦ ec81416_5232_1_1292 m ec81416_5232_1_56 (ec81416_5232_1_1121 m) (ec81416_5232_1_1195 m) (ec81416_5232_1_1303 m)

private theorem ec81416_5232_1_1418 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k) ec81416_5232_1_85 (ec81416_5232_1_1175 k) :=
  fun (k : Real) ↦ ec81416_5232_1_1299 k ec81416_5232_1_85 (ec81416_5232_1_1147 k) (ec81416_5232_1_1175 k) (ec81416_5232_1_1296 k)

private theorem ec81416_5232_1_1420 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m) ec81416_5232_1_7 (ec81416_5232_1_1204 m) :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m) ec81416_5232_1_7 (ec81416_5232_1_1121 m) (ec81416_5232_1_1204 m) (ec81416_5232_1_1308 m)

private theorem ec81416_5232_1_1421 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1124 i) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1124 i) (ec81416_5232_1_1414 D J c i genericMarker)

private theorem ec81416_5232_1_1422 :
    ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_5232_1_1121 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_61 ec81416_5232_1_7) :=
  fun (m : Real) ↦ ec81416_5232_1_1309 m ec81416_5232_1_7 (ec81416_5232_1_1121 m) (ec81416_5232_1_1204 m) (ec81416_5232_1_1308 m)

private theorem ec81416_5232_1_1424 :
    ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)) (ec81416_5232_1_1121 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_61 ec81416_5232_1_7) :=
  fun (m : Real) ↦ ec81416_5232_1_1310 m ec81416_5232_1_7 (ec81416_5232_1_1121 m) (ec81416_5232_1_1204 m) (ec81416_5232_1_1308 m)

private theorem ec81416_5232_1_1425 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i) ec81416_5232_1_3 ec81416_5232_1_310 :=
  fun (i : Real) ↦ ec81416_5232_1_1225 i ec81416_5232_1_3 (ec81416_5232_1_1124 i) ec81416_5232_1_310 (ec81416_5232_1_1375 i)

private theorem ec81416_5232_1_1426 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) ec81416_5232_1_54 (ec81416_5232_1_1181 J i) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1291 J i ec81416_5232_1_54 (ec81416_5232_1_1184 J i) (ec81416_5232_1_1181 J i) (ec81416_5232_1_1290 J i)

private theorem ec81416_5232_1_1427 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero m :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1122 J i) m (ec81416_5232_1_1407 D J c i genericMarker) (ec81416_5232_1_1163 J i m a)

private theorem ec81416_5232_1_1428 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m) ec81416_5232_1_41 ec81416_5232_1_376 :=
  fun (m : Real) ↦ ec81416_5232_1_1252 m ec81416_5232_1_41 ec81416_5232_1_455 ec81416_5232_1_376 (ec81416_5232_1_1383 m)

private theorem ec81416_5232_1_1429 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i) ec81416_5232_1_75 ec81416_5232_1_479 :=
  fun (i : Real) ↦ ec81416_5232_1_1241 i ec81416_5232_1_75 ec81416_5232_1_455 ec81416_5232_1_479 (ec81416_5232_1_1382 i)

private theorem ec81416_5232_1_1433 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k) ec81416_5232_1_20 ec81416_5232_1_291 :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k) ec81416_5232_1_20 (ec81416_5232_1_1231 D m k) ec81416_5232_1_291 (ec81416_5232_1_1323 D m k)

private theorem ec81416_5232_1_1434 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero m :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero m (ec81416_5232_1_1427 D J c i genericMarker m a)

private theorem ec81416_5232_1_1435 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1124 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_1124 i)).2.1 (ec81416_5232_1_1421 D J c i genericMarker)

private theorem ec81416_5232_1_1437 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT (ec81416_5232_1_709 D J c) (ec81416_5232_1_1172 i) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ ec81416_5232_1_1129 D J c (nat_lit 0) (ec81416_5232_1_1172 i) (ec81416_5232_1_1139 D J c (nat_lit 0) (ec81416_5232_1_1149 i) (ec81416_5232_1_1377 D J c i genericMarker))

private theorem ec81416_5232_1_1438 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k) ec81416_5232_1_120 (ec81416_5232_1_1251 k) :=
  fun (k : Real) ↦ ec81416_5232_1_1328 k ec81416_5232_1_120 ec81416_5232_1_51 (ec81416_5232_1_1251 k) (ec81416_5232_1_1325 k)

private theorem ec81416_5232_1_1439 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1149 i) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ ec81416_5232_1_1141 D J c (ec81416_5232_1_1149 i) (ec81416_5232_1_1131 D J c) (ec81416_5232_1_1129 D J c (nat_lit 1) (ec81416_5232_1_1149 i) (ec81416_5232_1_1377 D J c i genericMarker))

private theorem ec81416_5232_1_1440 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i) ec81416_5232_1_2 ec81416_5232_1_281 :=
  fun (i : Real) ↦ ec81416_5232_1_1246 i ec81416_5232_1_2 (ec81416_5232_1_1151 i) ec81416_5232_1_281 (ec81416_5232_1_1389 i)

private theorem ec81416_5232_1_1441 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) ec81416_5232_1_124 ec81416_5232_1_733 :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1339 D m k ec81416_5232_1_124 (ec81416_5232_1_1267 D m k) ec81416_5232_1_733 (ec81416_5232_1_1337 D m k)

private theorem ec81416_5232_1_1444 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ (ec81416_5232_1_1200 J i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules J).1 (ec81416_5232_1_1421 D J c i genericMarker)

private theorem ec81416_5232_1_1445 :
    ∀ (i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) ec81416_5232_1_114 (ec81416_5232_1_1230 i m) :=
  fun (i m : Real) ↦ ec81416_5232_1_1351 i m ec81416_5232_1_114 (ec81416_5232_1_1151 i) (ec81416_5232_1_1230 i m) (ec81416_5232_1_1356 i m)

private theorem ec81416_5232_1_1447 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1212 i)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_147 (nat_lit 1)) :=
  fun (i : Real) ↦ ec81416_5232_1_1228 i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec81416_5232_1_1425 i)

private theorem ec81416_5232_1_1451 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i) ec81416_5232_1_31 ec81416_5232_1_302 :=
  fun (i : Real) ↦ ec81416_5232_1_1241 i ec81416_5232_1_31 ec81416_5232_1_163 ec81416_5232_1_302 (ec81416_5232_1_1429 i)

private theorem ec81416_5232_1_1452 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k) ec81416_5232_1_40 ec81416_5232_1_312 :=
  fun (k : Real) ↦ ec81416_5232_1_1299 k ec81416_5232_1_40 (ec81416_5232_1_1118 k) ec81416_5232_1_312 (ec81416_5232_1_1418 k)

private theorem ec81416_5232_1_1455 :
    ∀ (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m) ec81416_5232_1_35 ec81416_5232_1_255 :=
  fun (m : Real) ↦ ec81416_5232_1_1292 m ec81416_5232_1_35 (ec81416_5232_1_1154 m) ec81416_5232_1_255 (ec81416_5232_1_1417 m)

private theorem ec81416_5232_1_1456 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1149 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1149 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_1149 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1149 i) (ec81416_5232_1_1439 D J c i genericMarker))

private theorem ec81416_5232_1_1459 :
    ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_5232_1_1154 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_61 (nat_lit 1)) :=
  fun (m : Real) ↦ ec81416_5232_1_1309 m (nat_lit 1) (ec81416_5232_1_1154 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec81416_5232_1_1420 m)

private theorem ec81416_5232_1_1460 :
    ∀ (D : Nat) (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_79 (nat_lit 1)) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1321 D m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892607992)) (ec81416_5232_1_1433 D m k)

private theorem ec81416_5232_1_1461 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) ec81416_5232_1_3 ec81416_5232_1_310 :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1291 J i ec81416_5232_1_3 (ec81416_5232_1_1164 J i) ec81416_5232_1_310 (ec81416_5232_1_1426 J i)

private theorem ec81416_5232_1_1462 :
    ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m)) (ec81416_5232_1_1154 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_61 (nat_lit 1)) :=
  fun (m : Real) ↦ ec81416_5232_1_1310 m (nat_lit 1) (ec81416_5232_1_1154 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec81416_5232_1_1420 m)

private theorem ec81416_5232_1_1463 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) ec81416_5232_1_143 (ec81416_5232_1_1320 J i) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1365 J i ec81416_5232_1_143 (ec81416_5232_1_99 J) (ec81416_5232_1_1320 J i) (ec81416_5232_1_1366 J i)

private theorem ec81416_5232_1_1470 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) ec81416_5232_1_76 ec81416_5232_1_478 :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1339 D m k ec81416_5232_1_76 ec81416_5232_1_455 ec81416_5232_1_478 (ec81416_5232_1_1441 D m k)

private theorem ec81416_5232_1_1474 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_189 (nat_lit 1)) :=
  fun (i : Real) ↦ ec81416_5232_1_1238 i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_5232_1_1451 i)

private theorem ec81416_5232_1_1476 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k) ec81416_5232_1_84 (ec81416_5232_1_1170 k) :=
  fun (k : Real) ↦ ec81416_5232_1_1328 k ec81416_5232_1_84 (ec81416_5232_1_1132 k) (ec81416_5232_1_1170 k) (ec81416_5232_1_1438 k)

private theorem ec81416_5232_1_1477 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_495 d) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)

private theorem ec81416_5232_1_1479 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) d t :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)

private theorem ec81416_5232_1_1480 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)

private theorem ec81416_5232_1_1481 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_495 d) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)

private theorem ec81416_5232_1_1482 :
    ∀ (D J : Nat) (c i m x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1478 D J c i m)

private theorem ec81416_5232_1_1483 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add k l) Bool.false :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1478 D J c i m)

private theorem ec81416_5232_1_1484 :
    ∀ (D J : Nat) (c i m : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add k l) (Bool.or s t) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1478 D J c i m)

private theorem ec81416_5232_1_1485 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add k l) Bool.true :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1478 D J c i m)

private theorem ec81416_5232_1_1486 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add k l) Bool.false :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_5232_1_1478 D J c i m)

private theorem ec81416_5232_1_1487 :
    ∀ (D J : Nat) (c i m : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.mul (Nat.succ n) k) s :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1478 D J c i m)

private theorem ec81416_5232_1_1488 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1478 D J c i m)

private theorem ec81416_5232_1_1489 :
    ∀ (D J : Nat) (c i m x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1478 D J c i m)

private theorem ec81416_5232_1_1491 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1150 J i) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1164 J i) (ec81416_5232_1_1150 J i) (ec81416_5232_1_1444 D J c i genericMarker) (ec81416_5232_1_1287 J i)

private theorem ec81416_5232_1_1492 :
    ∀ (D J : Nat) (c i m : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) ec81416_5232_1_455 ec81416_5232_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_455) (Nat.mul n ec81416_5232_1_535) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1482 D J c i m ec81416_5232_1_455 ec81416_5232_1_535

private theorem ec81416_5232_1_1493 :
    ∀ (D J : Nat) (c i m : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) ec81416_5232_1_108 ec81416_5232_1_515 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_515) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1482 D J c i m ec81416_5232_1_108 ec81416_5232_1_515

private theorem ec81416_5232_1_1498 :
    ∀ (J : Nat) (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_147 (nat_lit 1)) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1297 J i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec81416_5232_1_1461 J i)

private theorem ec81416_5232_1_1500 :
    ∀ (i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) ec81416_5232_1_68 (ec81416_5232_1_1197 i m) :=
  fun (i m : Real) ↦ ec81416_5232_1_1351 i m ec81416_5232_1_68 (ec81416_5232_1_1121 m) (ec81416_5232_1_1197 i m) (ec81416_5232_1_1445 i m)

private theorem ec81416_5232_1_1502 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i)) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ (ec81416_5232_1_1167 i m).1 (ec81416_5232_1_1427 D J c i genericMarker m a) ((ec81416_5232_1_1180 i).1 (ec81416_5232_1_1380 D J c i genericMarker))

private theorem ec81416_5232_1_1503 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_510 d) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)

private theorem ec81416_5232_1_1504 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)

private theorem ec81416_5232_1_1506 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) d t :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)

private theorem ec81416_5232_1_1507 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_510 d) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)

private theorem ec81416_5232_1_1509 :
    ∀ (D J : Nat) (c i m : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.mul (Nat.succ n) k) s :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1505 D J c i m)

private theorem ec81416_5232_1_1510 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add k l) Bool.true :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1505 D J c i m)

private theorem ec81416_5232_1_1511 :
    ∀ (D J : Nat) (c i m x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1505 D J c i m)

private theorem ec81416_5232_1_1512 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1505 D J c i m)

private theorem ec81416_5232_1_1513 :
    ∀ (D J : Nat) (c i m x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1505 D J c i m)

private theorem ec81416_5232_1_1514 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add k l) Bool.false :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1505 D J c i m)

private theorem ec81416_5232_1_1515 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add k l) Bool.false :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_5232_1_1505 D J c i m)

private theorem ec81416_5232_1_1516 :
    ∀ (D J : Nat) (c i m : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add k l) (Bool.or s t) :=
  fun (D J : Nat) (c i m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1505 D J c i m)

private theorem ec81416_5232_1_1518 :
    ∀ (D J : Nat) (c i m : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) ec81416_5232_1_108 ec81416_5232_1_531 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_531) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1511 D J c i m ec81416_5232_1_108 ec81416_5232_1_531

private theorem ec81416_5232_1_1519 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) ec81416_5232_1_5 ec81416_5232_1_276 :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1339 D m k ec81416_5232_1_5 ec81416_5232_1_163 ec81416_5232_1_276 (ec81416_5232_1_1470 D m k)

private theorem ec81416_5232_1_1521 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) ec81416_5232_1_146 (ec81416_5232_1_1298 D m) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1388 D m k ec81416_5232_1_146 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1298 D m) (ec81416_5232_1_1391 D m k)

private theorem ec81416_5232_1_1522 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) ec81416_5232_1_137 (ec81416_5232_1_1363 D m k) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1395 D m k ec81416_5232_1_137 (ec81416_5232_1_1147 k) (ec81416_5232_1_1363 D m k) (ec81416_5232_1_1394 D m k)

private theorem ec81416_5232_1_1524 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1158 i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_492 k)) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_5232_1_1158 i m) (ec81416_5232_1_492 k) a_1 (ec81416_5232_1_1502 D J c i genericMarker m a)

private theorem ec81416_5232_1_1526 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k) ec81416_5232_1_0 ec81416_5232_1_309 :=
  fun (k : Real) ↦ ec81416_5232_1_1328 k ec81416_5232_1_0 (ec81416_5232_1_1118 k) ec81416_5232_1_309 (ec81416_5232_1_1476 k)

private theorem ec81416_5232_1_1527 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1116 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1116 i))) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ (ec81416_5232_1_1167 i m).2.2.2.2.2.2.2.2.2.2.1 (ec81416_5232_1_1502 D J c i genericMarker m a)

private theorem ec81416_5232_1_1529 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1121 m) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1150 J i) (ec81416_5232_1_1121 m) (ec81416_5232_1_1491 D J c i genericMarker) (ec81416_5232_1_1277 J i m a)

private theorem ec81416_5232_1_1532 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) ec81416_5232_1_82 (ec81416_5232_1_1218 J i) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1365 J i ec81416_5232_1_82 (ec81416_5232_1_1149 i) (ec81416_5232_1_1218 J i) (ec81416_5232_1_1463 J i)

private theorem ec81416_5232_1_1537 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_573 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)

private theorem ec81416_5232_1_1539 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)

private theorem ec81416_5232_1_1540 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_573 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)

private theorem ec81416_5232_1_1542 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) d t :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)

private theorem ec81416_5232_1_1543 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1544 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1545 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1546 :
    ∀ (D J : Nat) (c i m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1547 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1548 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1549 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1550 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add k_1 l) Bool.true :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1551 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1552 :
    ∀ (D J : Nat) (c i m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1541 D J c i m k)

private theorem ec81416_5232_1_1553 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_572 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)

private theorem ec81416_5232_1_1554 :
    ∀ (i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) ec81416_5232_1_2 ec81416_5232_1_281 :=
  fun (i m : Real) ↦ ec81416_5232_1_1351 i m ec81416_5232_1_2 (ec81416_5232_1_1173 i m) ec81416_5232_1_281 (ec81416_5232_1_1500 i m)

private theorem ec81416_5232_1_1555 :
    ∀ (D J : Nat) (c i m k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) ec81416_5232_1_108 ec81416_5232_1_597 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_597) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1552 D J c i m k ec81416_5232_1_108 ec81416_5232_1_597

private theorem ec81416_5232_1_1556 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_572 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)

private theorem ec81416_5232_1_1557 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)

private theorem ec81416_5232_1_1558 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) d t :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)

private theorem ec81416_5232_1_1560 :
    ∀ (D J : Nat) (c i m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1561 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1562 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add k_1 l) Bool.true :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1563 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1564 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1566 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1567 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1568 :
    ∀ (D J : Nat) (c i m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1569 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1570 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_5232_1_1559 D J c i m k)

private theorem ec81416_5232_1_1571 :
    ∀ (D J : Nat) (c i m k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) ec81416_5232_1_108 ec81416_5232_1_589 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_589) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1560 D J c i m k ec81416_5232_1_108 ec81416_5232_1_589

private theorem ec81416_5232_1_1572 :
    ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_234 (nat_lit 1)) :=
  fun (k : Real) ↦ ec81416_5232_1_1329 k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892608120)) (ec81416_5232_1_1526 k)

private theorem ec81416_5232_1_1574 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) d t :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)

private theorem ec81416_5232_1_1575 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_617 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)

private theorem ec81416_5232_1_1576 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)

private theorem ec81416_5232_1_1577 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_617 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)

private theorem ec81416_5232_1_1579 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1580 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1581 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add k_1 l) Bool.true :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1582 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1583 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1584 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1585 :
    ∀ (D J : Nat) (c i m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1586 :
    ∀ (D J : Nat) (c i m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1587 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1588 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1589 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (D J : Nat) (c i m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1578 D J c i m k)

private theorem ec81416_5232_1_1590 :
    ∀ (D J : Nat) (c i m k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) ec81416_5232_1_108 ec81416_5232_1_631 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_631) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1585 D J c i m k ec81416_5232_1_108 ec81416_5232_1_631

private theorem ec81416_5232_1_1591 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) ec81416_5232_1_21 ec81416_5232_1_305 :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1365 J i ec81416_5232_1_21 (ec81416_5232_1_1184 J i) ec81416_5232_1_305 (ec81416_5232_1_1532 J i)

private theorem ec81416_5232_1_1592 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) ec81416_5232_1_71 (ec81416_5232_1_1257 D m) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1388 D m k ec81416_5232_1_71 ec81416_5232_1_455 (ec81416_5232_1_1257 D m) (ec81416_5232_1_1521 D m k)

private theorem ec81416_5232_1_1593 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) ec81416_5232_1_57 (ec81416_5232_1_1282 D m k) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1395 D m k ec81416_5232_1_57 (ec81416_5232_1_1182 D m) (ec81416_5232_1_1282 D m k) (ec81416_5232_1_1522 D m k)

private theorem ec81416_5232_1_1594 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1162 D m))) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false m (ec81416_5232_1_1162 D m)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec81416_5232_1_108 (ec81416_5232_1_1122 J i) m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt (ec81416_5232_1_1122 J i) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_5232_1_1122 J i) ec81416_5232_1_108) (ec81416_5232_1_1150 J i) ec81416_5232_1_163 (ec81416_5232_1_50 (nat_lit 0) (nat_lit 0) (ec81416_5232_1_1122 J i) ec81416_5232_1_108 (ec81416_5232_1_1407 D J c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec81416_5232_1_163 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1150 J i) ec81416_5232_1_327 (ec81416_5232_1_1491 D J c i genericMarker)))) (ec81416_5232_1_1163 J i m a))

private theorem ec81416_5232_1_1595 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) ec81416_5232_1_17 ec81416_5232_1_262 :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1388 D m k ec81416_5232_1_17 (ec81416_5232_1_1206 D m) ec81416_5232_1_262 (ec81416_5232_1_1592 D m k)

private theorem ec81416_5232_1_1596 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) ec81416_5232_1_13 ec81416_5232_1_290 :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1395 D m k ec81416_5232_1_13 (ec81416_5232_1_1231 D m k) ec81416_5232_1_290 (ec81416_5232_1_1593 D m k)

private theorem ec81416_5232_1_1597 :
    ∀ (D : Nat) (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_215 (nat_lit 1)) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1390 D m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47160)) (ec81416_5232_1_1595 D m k)

private theorem ec81416_5232_1_1598 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_486 (ec81416_5232_1_1469 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_486 (ec81416_5232_1_99 J) (ec81416_5232_1_1469 D J c i m) (ec81416_5232_1_1480 D J c i m)

private theorem ec81416_5232_1_1599 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_498 (ec81416_5232_1_1494 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_498 (ec81416_5232_1_1121 m) (ec81416_5232_1_1494 D J c i m) (ec81416_5232_1_1504 D J c i m)

private theorem ec81416_5232_1_1600 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_551 (ec81416_5232_1_1533 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_551 (ec81416_5232_1_1118 k) (ec81416_5232_1_1533 D J c i m k) (ec81416_5232_1_1539 D J c i m k)

private theorem ec81416_5232_1_1601 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_558 (ec81416_5232_1_1535 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_558 (ec81416_5232_1_1118 k) (ec81416_5232_1_1535 D J c i m k) (ec81416_5232_1_1557 D J c i m k)

private theorem ec81416_5232_1_1602 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_587 (ec81416_5232_1_1565 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_587 (ec81416_5232_1_1147 k) (ec81416_5232_1_1565 D J c i m k) (ec81416_5232_1_1576 D J c i m k)

private theorem ec81416_5232_1_1603 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_468 (ec81416_5232_1_1454 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_468 (ec81416_5232_1_1184 J i) (ec81416_5232_1_1454 D J c i m) (ec81416_5232_1_1598 D J c i m)

private theorem ec81416_5232_1_1604 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero k :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec81416_5232_1_80 (ec81416_5232_1_1214 k) (Nat.add ec81416_5232_1_311 ec81416_5232_1_453) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero k (nat_lit 0) (ec81416_5232_1_93 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_5232_1_1245 k)) (ec81416_5232_1_1250 k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_5232_1_1381 k)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1245 k) ec81416_5232_1_311 ec81416_5232_1_453 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1245 k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_492 k) (nat_lit 0) ec81416_5232_1_223 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1245 k)) (ec81416_5232_1_1254 k ec81416_5232_1_22 (ec81416_5232_1_492 k) (ec81416_5232_1_1165 k) (ec81416_5232_1_1259 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1158 i m) (ec81416_5232_1_492 k) (ec81416_5232_1_1502 D J c i genericMarker m a) a_1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_5232_1_1245 k) (ec81416_5232_1_492 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) k) ec81416_5232_1_222 ec81416_5232_1_188 (ec81416_5232_1_1250 k ec81416_5232_1_22 (ec81416_5232_1_492 k) (ec81416_5232_1_1165 k) (ec81416_5232_1_1259 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1245 k) k ec81416_5232_1_118 (nat_lit 2) (ec81416_5232_1_1254 k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_5232_1_1381 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_5232_1_492 k) k Bool.false (nat_lit 2) (nat_lit 0) (ec81416_5232_1_1187 k))))

private theorem ec81416_5232_1_1605 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ (ec81416_5232_1_1140 c k).1 hc (ec81416_5232_1_1604 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1606 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k)) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ (ec81416_5232_1_1140 c k).2.2.2.2.2.2.2.2.2.2.1 (ec81416_5232_1_1605 D J c hc i genericMarker m k a a_1)

private theorem ec81416_5232_1_1607 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_492 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_5232_1_492 k) k Bool.false (nat_lit 2) (nat_lit 1) (ec81416_5232_1_1187 k) ((by decide +kernel))).1 (ec81416_5232_1_1604 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1608 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_482 (ec81416_5232_1_1471 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_482 (ec81416_5232_1_1164 J i) (ec81416_5232_1_1471 D J c i m) (ec81416_5232_1_1599 D J c i m)

private theorem ec81416_5232_1_1609 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1154 m) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m) (Nat.add ec81416_5232_1_382 ec81416_5232_1_444) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1154 m) (nat_lit 0) ec81416_5232_1_132 (ec81416_5232_1_1324 m) (ec81416_5232_1_1459 m) (nat_lit 0) ((by decide +kernel)) Bool.false (ec81416_5232_1_1322 m ec81416_5232_1_382 ec81416_5232_1_444 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1313 m) ec81416_5232_1_283 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1313 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1121 m) (nat_lit 0) ec81416_5232_1_194 (ec81416_5232_1_1318 m) (ec81416_5232_1_1424 m) (ec81416_5232_1_1529 D J c i genericMarker m a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1313 m) (ec81416_5232_1_1160 m) (ec81416_5232_1_1154 m) ec81416_5232_1_254 ec81416_5232_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1313 m) (ec81416_5232_1_1121 m) ec81416_5232_1_225 (nat_lit 100) (ec81416_5232_1_1422 m)) (ec81416_5232_1_1462 m) (ec81416_5232_1_1189 m)))

private theorem ec81416_5232_1_1610 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ (ec81416_5232_1_1178 D m).1 (ec81416_5232_1_1609 D J c i genericMarker m a)

private theorem ec81416_5232_1_1611 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_463 (ec81416_5232_1_1448 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_463 (ec81416_5232_1_49 J) (ec81416_5232_1_1448 D J c i m) (ec81416_5232_1_1603 D J c i m)

private theorem ec81416_5232_1_1612 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_523 (ec81416_5232_1_1528 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_523 (ec81416_5232_1_26 c) (ec81416_5232_1_1528 D J c i m k) (ec81416_5232_1_1600 D J c i m k)

private theorem ec81416_5232_1_1613 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_533 (ec81416_5232_1_1531 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_533 (ec81416_5232_1_26 c) (ec81416_5232_1_1531 D J c i m k) (ec81416_5232_1_1601 D J c i m k)

private theorem ec81416_5232_1_1614 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m)) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ (ec81416_5232_1_1213 D m).1 (ec81416_5232_1_1434 D J c i genericMarker m a) (ec81416_5232_1_1610 D J c i genericMarker m a)

private theorem ec81416_5232_1_1615 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_475 (ec81416_5232_1_1465 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_475 (ec81416_5232_1_1150 J i) (ec81416_5232_1_1465 D J c i m) (ec81416_5232_1_1608 D J c i m)

private theorem ec81416_5232_1_1616 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_576 (ec81416_5232_1_1534 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_576 (ec81416_5232_1_1182 D m) (ec81416_5232_1_1534 D J c i m k) (ec81416_5232_1_1602 D J c i m k)

private theorem ec81416_5232_1_1617 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_449 (ec81416_5232_1_1436 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_449 (ec81416_5232_1_1172 i) (ec81416_5232_1_1436 D J c i m) (ec81416_5232_1_1611 D J c i m)

private theorem ec81416_5232_1_1618 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_461 (ec81416_5232_1_1450 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_461 (ec81416_5232_1_1172 i) (ec81416_5232_1_1450 D J c i m) (ec81416_5232_1_1615 D J c i m)

private theorem ec81416_5232_1_1619 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_509 (ec81416_5232_1_1520 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_509 (ec81416_5232_1_1152 c k) (ec81416_5232_1_1520 D J c i m k) (ec81416_5232_1_1612 D J c i m k)

private theorem ec81416_5232_1_1620 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_431 (ec81416_5232_1_1419 D J c m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_431 (ec81416_5232_1_1149 i) (ec81416_5232_1_1419 D J c m) (ec81416_5232_1_1617 D J c i m)

private theorem ec81416_5232_1_1621 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) (ec81416_5232_1_1149 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_495 ec81416_5232_1_431) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1481 D J c i m ec81416_5232_1_431 (ec81416_5232_1_1149 i) (ec81416_5232_1_1419 D J c m) (ec81416_5232_1_1617 D J c i m)

private theorem ec81416_5232_1_1622 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_516 (ec81416_5232_1_1523 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_516 (ec81416_5232_1_1152 c k) (ec81416_5232_1_1523 D J c i m k) (ec81416_5232_1_1613 D J c i m k)

private theorem ec81416_5232_1_1623 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)) (ec81416_5232_1_1118 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_617 ec81416_5232_1_560) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1575 D J c i m k ec81416_5232_1_560 (ec81416_5232_1_1118 k) (ec81416_5232_1_1530 D J c i m k) (ec81416_5232_1_1616 D J c i m k)

private theorem ec81416_5232_1_1624 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_560 (ec81416_5232_1_1530 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_560 (ec81416_5232_1_1118 k) (ec81416_5232_1_1530 D J c i m k) (ec81416_5232_1_1616 D J c i m k)

private theorem ec81416_5232_1_1625 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_402 (ec81416_5232_1_1410 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_402 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1410 D m) (ec81416_5232_1_1620 D J c i m)

private theorem ec81416_5232_1_1626 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) (ec81416_5232_1_1126 D J c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_495 ec81416_5232_1_402) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1481 D J c i m ec81416_5232_1_402 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1410 D m) (ec81416_5232_1_1620 D J c i m)

private theorem ec81416_5232_1_1627 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_451 (ec81416_5232_1_1442 D J c m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_451 (ec81416_5232_1_1149 i) (ec81416_5232_1_1442 D J c m) (ec81416_5232_1_1618 D J c i m)

private theorem ec81416_5232_1_1628 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)) (ec81416_5232_1_1149 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_510 ec81416_5232_1_451) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1503 D J c i m ec81416_5232_1_451 (ec81416_5232_1_1149 i) (ec81416_5232_1_1442 D J c m) (ec81416_5232_1_1618 D J c i m)

private theorem ec81416_5232_1_1629 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_497 (ec81416_5232_1_1501 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_497 (ec81416_5232_1_1151 i) (ec81416_5232_1_1501 D J c i m k) (ec81416_5232_1_1619 D J c i m k)

private theorem ec81416_5232_1_1630 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_494 (ec81416_5232_1_1508 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_494 (ec81416_5232_1_1151 i) (ec81416_5232_1_1508 D J c i m k) (ec81416_5232_1_1622 D J c i m k)

private theorem ec81416_5232_1_1631 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_354 (ec81416_5232_1_1372 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_354 (ec81416_5232_1_1198 m) (ec81416_5232_1_1372 D m) (ec81416_5232_1_1625 D J c i m)

private theorem ec81416_5232_1_1632 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_415 (ec81416_5232_1_1431 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_415 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1431 D m) (ec81416_5232_1_1627 D J c i m)

private theorem ec81416_5232_1_1633 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_527 (ec81416_5232_1_1525 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_527 (ec81416_5232_1_26 c) (ec81416_5232_1_1525 D J c i m k) (ec81416_5232_1_1624 D J c i m k)

private theorem ec81416_5232_1_1634 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT ec81416_5232_1_160 (ec81416_5232_1_1149 i) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_5232_1_1149 i) ec81416_5232_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_1149 i) ec81416_5232_1_160) (ec81416_5232_1_1172 i) ec81416_5232_1_540 (ec81416_5232_1_78 (nat_lit 64) (ec81416_5232_1_1149 i) ec81416_5232_1_108 (ec81416_5232_1_1439 D J c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec81416_5232_1_189 (ec81416_5232_1_1210 i) (Nat.add ec81416_5232_1_739 ec81416_5232_1_723) ec81416_5232_1_540 (ec81416_5232_1_1172 i) (Nat.add ec81416_5232_1_344 ec81416_5232_1_410) (ec81416_5232_1_245 ec81416_5232_1_144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1258 i) ec81416_5232_1_163 ec81416_5232_1_476 ec81416_5232_1_344 ec81416_5232_1_410 (ec81416_5232_1_1238 i ec81416_5232_1_31 ec81416_5232_1_163 ec81416_5232_1_302 (ec81416_5232_1_1429 i)) (ec81416_5232_1_1265 i ec81416_5232_1_455 ec81416_5232_1_399 (nat_lit 64) (ec81416_5232_1_1238 i ec81416_5232_1_75 ec81416_5232_1_455 ec81416_5232_1_479 (ec81416_5232_1_1382 i)))) (ec81416_5232_1_1242 i ec81416_5232_1_144 (ec81416_5232_1_1172 i) ec81416_5232_1_730 (ec81416_5232_1_1248 i)) (nat_lit 9) ((by decide +kernel)) (ec81416_5232_1_1274 i ec81416_5232_1_739 ec81416_5232_1_723 Bool.true Bool.true (ec81416_5232_1_1274 i ec81416_5232_1_437 ec81416_5232_1_563 Bool.false Bool.true (ec81416_5232_1_1262 i ec81416_5232_1_405 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1258 i) ec81416_5232_1_163 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_371 (nat_lit 0) (ec81416_5232_1_1242 i ec81416_5232_1_31 ec81416_5232_1_163 ec81416_5232_1_302 (ec81416_5232_1_1429 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_5232_1_1258 i)) ec81416_5232_1_327)) (ec81416_5232_1_1262 i ec81416_5232_1_529 Bool.true (nat_lit 63) (ec81416_5232_1_1269 i ec81416_5232_1_465 ec81416_5232_1_176 ec81416_5232_1_414 ec81416_5232_1_365 (ec81416_5232_1_1263 i ec81416_5232_1_455 ec81416_5232_1_398 (nat_lit 10) (ec81416_5232_1_1242 i ec81416_5232_1_75 ec81416_5232_1_455 ec81416_5232_1_479 (ec81416_5232_1_1382 i))) (ec81416_5232_1_1265 i ec81416_5232_1_108 ec81416_5232_1_287 (nat_lit 7) (ec81416_5232_1_1474 i)) ec81416_5232_1_1110))) (ec81416_5232_1_1274 i ec81416_5232_1_562 ec81416_5232_1_408 Bool.true Bool.true (ec81416_5232_1_1262 i ec81416_5232_1_525 Bool.true (nat_lit 9) (ec81416_5232_1_1269 i ec81416_5232_1_167 (ec81416_5232_1_1172 i) ec81416_5232_1_339 ec81416_5232_1_435 (ec81416_5232_1_1263 i ec81416_5232_1_108 ec81416_5232_1_297 (nat_lit 2097152) (ec81416_5232_1_1242 i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_5232_1_1451 i))) (ec81416_5232_1_1238 i ec81416_5232_1_144 (ec81416_5232_1_1172 i) ec81416_5232_1_730 (ec81416_5232_1_1248 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_5232_1_167 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1172 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_5232_1_135 (ec81416_5232_1_882 D J c) (Nat.add ec81416_5232_1_491 ec81416_5232_1_493) ec81416_5232_1_167 (ec81416_5232_1_1126 D J c) (Nat.mul (nat_lit 2097152) ec81416_5232_1_187) (ec81416_5232_1_161 ec81416_5232_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1145 D J c) ec81416_5232_1_108 ec81416_5232_1_187 (nat_lit 2097152) (ec81416_5232_1_1136 D J c (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_5232_1_1138 D J c))) (ec81416_5232_1_1134 D J c ec81416_5232_1_55 (ec81416_5232_1_1126 D J c) ec81416_5232_1_575 (ec81416_5232_1_1143 D J c)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1145 D J c) ec81416_5232_1_491 ec81416_5232_1_493 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1145 D J c) ec81416_5232_1_466 Bool.false (nat_lit 1048575) (ec81416_5232_1_1133 D J c ec81416_5232_1_168 ec81416_5232_1_441 ec81416_5232_1_286 ec81416_5232_1_295 (ec81416_5232_1_1128 D J c ec81416_5232_1_108 ec81416_5232_1_214 (nat_lit 2) (ec81416_5232_1_1134 D J c (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_5232_1_1138 D J c))) (ec81416_5232_1_1136 D J c ec81416_5232_1_46 ec81416_5232_1_441 ec81416_5232_1_266 (ec81416_5232_1_1125 D J c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_5232_1_441 ec81416_5232_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec81416_5232_1_441 ec81416_5232_1_108 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (ec81416_5232_1_1133 D J c (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_5232_1_441) (ec81416_5232_1_1126 D J c) ec81416_5232_1_337 ec81416_5232_1_361 (ec81416_5232_1_1128 D J c ec81416_5232_1_441 ec81416_5232_1_288 (nat_lit 1048576) (ec81416_5232_1_1134 D J c ec81416_5232_1_46 ec81416_5232_1_441 ec81416_5232_1_266 (ec81416_5232_1_1125 D J c))) (ec81416_5232_1_1136 D J c ec81416_5232_1_55 (ec81416_5232_1_1126 D J c) ec81416_5232_1_575 (ec81416_5232_1_1143 D J c)) (ec81416_5232_1_1135 D J c ec81416_5232_1_441 (ec81416_5232_1_712 D J c ec81416_5232_1_175 ec81416_5232_1_460 (ec81416_5232_1_1007 D J c))).1))) (ec81416_5232_1_1437 D J c i genericMarker)))) (ec81416_5232_1_1262 i ec81416_5232_1_373 Bool.true (nat_lit 20971071) (ec81416_5232_1_1269 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1258 i)) (ec81416_5232_1_1474 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec81416_5232_1_1635 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_315 (ec81416_5232_1_1361 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_315 (ec81416_5232_1_109 D) (ec81416_5232_1_1361 D m) (ec81416_5232_1_1631 D J c i m)

private theorem ec81416_5232_1_1636 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_481 (ec81416_5232_1_1495 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_481 (ec81416_5232_1_1121 m) (ec81416_5232_1_1495 D J c i m k) (ec81416_5232_1_1629 D J c i m k)

private theorem ec81416_5232_1_1637 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_383 (ec81416_5232_1_1409 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_383 (ec81416_5232_1_1198 m) (ec81416_5232_1_1409 D m) (ec81416_5232_1_1632 D J c i m)

private theorem ec81416_5232_1_1638 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_485 (ec81416_5232_1_1497 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_485 (ec81416_5232_1_1121 m) (ec81416_5232_1_1497 D J c i m k) (ec81416_5232_1_1630 D J c i m k)

private theorem ec81416_5232_1_1639 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_201 (ec81416_5232_1_1224 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_201 (ec81416_5232_1_1208 D m) (ec81416_5232_1_1224 D m) (ec81416_5232_1_1635 D J c i m)

private theorem ec81416_5232_1_1640 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_130 (ec81416_5232_1_694 D) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_130 (ec81416_5232_1_1176 m) (ec81416_5232_1_694 D) (ec81416_5232_1_1639 D J c i m)

private theorem ec81416_5232_1_1641 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_511 (ec81416_5232_1_1517 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_511 (ec81416_5232_1_1152 c k) (ec81416_5232_1_1517 D J c i m k) (ec81416_5232_1_1633 D J c i m k)

private theorem ec81416_5232_1_1642 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_366 (ec81416_5232_1_1385 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_366 (ec81416_5232_1_109 D) (ec81416_5232_1_1385 D m) (ec81416_5232_1_1637 D J c i m)

private theorem ec81416_5232_1_1643 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_477 (ec81416_5232_1_1472 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_477 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1472 D J c i m k) (ec81416_5232_1_1636 D J c i m k)

private theorem ec81416_5232_1_1644 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_64 ec81416_5232_1_586 :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_64 (ec81416_5232_1_48 D) ec81416_5232_1_586 (ec81416_5232_1_1640 D J c i m)

private theorem ec81416_5232_1_1645 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_474 (ec81416_5232_1_1475 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_474 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1475 D J c i m k) (ec81416_5232_1_1638 D J c i m k)

private theorem ec81416_5232_1_1646 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_300 (ec81416_5232_1_1353 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_300 (ec81416_5232_1_1208 D m) (ec81416_5232_1_1353 D m) (ec81416_5232_1_1642 D J c i m)

private theorem ec81416_5232_1_1647 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) ec81416_5232_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_495 ec81416_5232_1_10) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1481 D J c i m ec81416_5232_1_10 ec81416_5232_1_455 ec81416_5232_1_263 (ec81416_5232_1_1644 D J c i m)

private theorem ec81416_5232_1_1648 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_10 ec81416_5232_1_263 :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1479 D J c i m ec81416_5232_1_10 ec81416_5232_1_455 ec81416_5232_1_263 (ec81416_5232_1_1644 D J c i m)

private theorem ec81416_5232_1_1649 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_496 (ec81416_5232_1_1496 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_496 (ec81416_5232_1_1151 i) (ec81416_5232_1_1496 D J c i m k) (ec81416_5232_1_1641 D J c i m k)

private theorem ec81416_5232_1_1650 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_220 (ec81416_5232_1_1240 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_220 (ec81416_5232_1_1176 m) (ec81416_5232_1_1240 D m) (ec81416_5232_1_1646 D J c i m)

private theorem ec81416_5232_1_1651 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_495 (nat_lit 1)) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1481 D J c i m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 544443479398527765070345993783411435110400)) (ec81416_5232_1_1648 D J c i m)

private theorem ec81416_5232_1_1652 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_458 (ec81416_5232_1_1466 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_458 (ec81416_5232_1_1149 i) (ec81416_5232_1_1466 D J c i m k) (ec81416_5232_1_1643 D J c i m k)

private theorem ec81416_5232_1_1653 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_459 (ec81416_5232_1_1467 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_459 (ec81416_5232_1_1149 i) (ec81416_5232_1_1467 D J c i m k) (ec81416_5232_1_1645 D J c i m k)

private theorem ec81416_5232_1_1654 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_5232_1_108) (Nat.mul (nat_lit 1048576) ec81416_5232_1_515) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1493 D J c i m (nat_lit 1048576) (ec81416_5232_1_1651 D J c i m)

private theorem ec81416_5232_1_1655 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_121 (ec81416_5232_1_1199 m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_121 (ec81416_5232_1_48 D) (ec81416_5232_1_1199 m) (ec81416_5232_1_1650 D J c i m)

private theorem ec81416_5232_1_1656 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_489 (ec81416_5232_1_1490 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_489 (ec81416_5232_1_1121 m) (ec81416_5232_1_1490 D J c i m k) (ec81416_5232_1_1649 D J c i m k)

private theorem ec81416_5232_1_1657 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)) (ec81416_5232_1_1154 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_510 ec81416_5232_1_63) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1503 D J c i m ec81416_5232_1_63 (ec81416_5232_1_1154 m) ec81416_5232_1_598 (ec81416_5232_1_1655 D J c i m)

private theorem ec81416_5232_1_1658 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_63 ec81416_5232_1_598 :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_63 (ec81416_5232_1_1154 m) ec81416_5232_1_598 (ec81416_5232_1_1655 D J c i m)

private theorem ec81416_5232_1_1659 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_448 (ec81416_5232_1_1458 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_448 ec81416_5232_1_51 (ec81416_5232_1_1458 D J c i m k) (ec81416_5232_1_1652 D J c i m k)

private theorem ec81416_5232_1_1660 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_452 (ec81416_5232_1_1464 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_452 ec81416_5232_1_51 (ec81416_5232_1_1464 D J c i m k) (ec81416_5232_1_1653 D J c i m k)

private theorem ec81416_5232_1_1661 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_36 ec81416_5232_1_322 :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1506 D J c i m ec81416_5232_1_36 ec81416_5232_1_455 ec81416_5232_1_322 (ec81416_5232_1_1658 D J c i m)

private theorem ec81416_5232_1_1662 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_510 (nat_lit 1)) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1503 D J c i m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58153724815590056542583403203723264000)) (ec81416_5232_1_1661 D J c i m)

private theorem ec81416_5232_1_1663 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_433 (ec81416_5232_1_1449 D J c m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_433 (ec81416_5232_1_1124 i) (ec81416_5232_1_1449 D J c m k) (ec81416_5232_1_1659 D J c i m k)

private theorem ec81416_5232_1_1664 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)) (ec81416_5232_1_1124 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_573 ec81416_5232_1_433) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1537 D J c i m k ec81416_5232_1_433 (ec81416_5232_1_1124 i) (ec81416_5232_1_1449 D J c m k) (ec81416_5232_1_1659 D J c i m k)

private theorem ec81416_5232_1_1665 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_469 (ec81416_5232_1_1468 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_469 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1468 D J c i m k) (ec81416_5232_1_1656 D J c i m k)

private theorem ec81416_5232_1_1666 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_429 (ec81416_5232_1_1453 D J c m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_429 (ec81416_5232_1_1124 i) (ec81416_5232_1_1453 D J c m k) (ec81416_5232_1_1660 D J c i m k)

private theorem ec81416_5232_1_1667 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)) (ec81416_5232_1_1124 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_572 ec81416_5232_1_429) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1553 D J c i m k ec81416_5232_1_429 (ec81416_5232_1_1124 i) (ec81416_5232_1_1453 D J c m k) (ec81416_5232_1_1660 D J c i m k)

private theorem ec81416_5232_1_1668 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_5232_1_108) (Nat.mul (nat_lit 1048576) ec81416_5232_1_531) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1518 D J c i m (nat_lit 1048576) (ec81416_5232_1_1662 D J c i m)

private theorem ec81416_5232_1_1669 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_391 (ec81416_5232_1_1423 D J c m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_391 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1423 D J c m k) (ec81416_5232_1_1663 D J c i m k)

private theorem ec81416_5232_1_1670 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_456 (ec81416_5232_1_1457 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_456 (ec81416_5232_1_1164 J i) (ec81416_5232_1_1457 D J c i m k) (ec81416_5232_1_1665 D J c i m k)

private theorem ec81416_5232_1_1671 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_390 (ec81416_5232_1_1432 D J c m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_390 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1432 D J c m k) (ec81416_5232_1_1666 D J c i m k)

private theorem ec81416_5232_1_1672 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_357 (ec81416_5232_1_1411 D J c m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_357 (ec81416_5232_1_1132 k) (ec81416_5232_1_1411 D J c m) (ec81416_5232_1_1669 D J c i m k)

private theorem ec81416_5232_1_1673 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_370 (ec81416_5232_1_1415 D J c m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_370 (ec81416_5232_1_1132 k) (ec81416_5232_1_1415 D J c m) (ec81416_5232_1_1671 D J c i m k)

private theorem ec81416_5232_1_1674 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_438 (ec81416_5232_1_1446 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_438 (ec81416_5232_1_1150 J i) (ec81416_5232_1_1446 D J c i m k) (ec81416_5232_1_1670 D J c i m k)

private theorem ec81416_5232_1_1675 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_270 (ec81416_5232_1_1384 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_270 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1384 D m) (ec81416_5232_1_1672 D J c i m k)

private theorem ec81416_5232_1_1676 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_293 (ec81416_5232_1_1406 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_293 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1406 D m) (ec81416_5232_1_1673 D J c i m k)

private theorem ec81416_5232_1_1677 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_417 (ec81416_5232_1_1443 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_417 ec81416_5232_1_51 (ec81416_5232_1_1443 D J c i m k) (ec81416_5232_1_1674 D J c i m k)

private theorem ec81416_5232_1_1678 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)) ec81416_5232_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_573 ec81416_5232_1_196) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1537 D J c i m k ec81416_5232_1_196 ec81416_5232_1_455 (ec81416_5232_1_1374 D m) (ec81416_5232_1_1675 D J c i m k)

private theorem ec81416_5232_1_1679 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_196 (ec81416_5232_1_1374 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_196 ec81416_5232_1_455 (ec81416_5232_1_1374 D m) (ec81416_5232_1_1675 D J c i m k)

private theorem ec81416_5232_1_1680 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_192 (ec81416_5232_1_1370 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_192 (ec81416_5232_1_1196 D m) (ec81416_5232_1_1370 D m) (ec81416_5232_1_1676 D J c i m k)

private theorem ec81416_5232_1_1681 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_388 (ec81416_5232_1_1430 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_388 (ec81416_5232_1_1149 i) (ec81416_5232_1_1430 D J c i m k) (ec81416_5232_1_1677 D J c i m k)

private theorem ec81416_5232_1_1682 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_127 (ec81416_5232_1_1347 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_127 (ec81416_5232_1_1185 D m) (ec81416_5232_1_1347 D m) (ec81416_5232_1_1679 D J c i m k)

private theorem ec81416_5232_1_1683 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_122 (ec81416_5232_1_1360 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_122 ec81416_5232_1_455 (ec81416_5232_1_1360 D m) (ec81416_5232_1_1680 D J c i m k)

private theorem ec81416_5232_1_1684 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)) ec81416_5232_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_572 ec81416_5232_1_122) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1553 D J c i m k ec81416_5232_1_122 ec81416_5232_1_455 (ec81416_5232_1_1360 D m) (ec81416_5232_1_1680 D J c i m k)

private theorem ec81416_5232_1_1685 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_72 (ec81416_5232_1_1203 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_72 (ec81416_5232_1_1206 D m) (ec81416_5232_1_1203 D m) (ec81416_5232_1_1682 D J c i m k)

private theorem ec81416_5232_1_1686 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)) (ec81416_5232_1_1124 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_617 ec81416_5232_1_335) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1575 D J c i m k ec81416_5232_1_335 (ec81416_5232_1_1124 i) (ec81416_5232_1_1416 D J c m k) (ec81416_5232_1_1681 D J c i m k)

private theorem ec81416_5232_1_1687 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_335 (ec81416_5232_1_1416 D J c m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_335 (ec81416_5232_1_1124 i) (ec81416_5232_1_1416 D J c m k) (ec81416_5232_1_1681 D J c i m k)

private theorem ec81416_5232_1_1688 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_53 (ec81416_5232_1_1261 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_53 (ec81416_5232_1_1185 D m) (ec81416_5232_1_1261 D m) (ec81416_5232_1_1683 D J c i m k)

private theorem ec81416_5232_1_1689 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_42 ec81416_5232_1_313 :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1542 D J c i m k ec81416_5232_1_42 (ec81416_5232_1_1162 D m) ec81416_5232_1_313 (ec81416_5232_1_1685 D J c i m k)

private theorem ec81416_5232_1_1690 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_27 ec81416_5232_1_259 :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1558 D J c i m k ec81416_5232_1_27 (ec81416_5232_1_1206 D m) ec81416_5232_1_259 (ec81416_5232_1_1688 D J c i m k)

private theorem ec81416_5232_1_1691 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_267 (ec81416_5232_1_1373 D J c m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_267 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1373 D J c m k) (ec81416_5232_1_1687 D J c i m k)

private theorem ec81416_5232_1_1692 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_573 (nat_lit 1)) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1537 D J c i m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 253529999153063918850168632116900)) (ec81416_5232_1_1689 D J c i m k)

private theorem ec81416_5232_1_1693 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_572 (nat_lit 1)) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1553 D J c i m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 190147469141652448771897602867300)) (ec81416_5232_1_1690 D J c i m k)

private theorem ec81416_5232_1_1694 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_208 (ec81416_5232_1_1355 D m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_208 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1355 D m k) (ec81416_5232_1_1691 D J c i m k)

private theorem ec81416_5232_1_1695 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_5232_1_108) (Nat.mul (nat_lit 1048576) ec81416_5232_1_597) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1555 D J c i m k (nat_lit 1048576) (ec81416_5232_1_1692 D J c i m k)

private theorem ec81416_5232_1_1696 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_141 (ec81416_5232_1_1283 D m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_141 (ec81416_5232_1_1132 k) (ec81416_5232_1_1283 D m k) (ec81416_5232_1_1694 D J c i m k)

private theorem ec81416_5232_1_1697 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_60 ec81416_5232_1_585 :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_60 (ec81416_5232_1_1231 D m k) ec81416_5232_1_585 (ec81416_5232_1_1696 D J c i m k)

private theorem ec81416_5232_1_1698 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)) (ec81416_5232_1_1231 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_617 ec81416_5232_1_60) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1575 D J c i m k ec81416_5232_1_60 (ec81416_5232_1_1231 D m k) ec81416_5232_1_585 (ec81416_5232_1_1696 D J c i m k)

private theorem ec81416_5232_1_1699 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_33 ec81416_5232_1_279 :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1574 D J c i m k ec81416_5232_1_33 ec81416_5232_1_455 ec81416_5232_1_279 (ec81416_5232_1_1697 D J c i m k)

private theorem ec81416_5232_1_1700 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_617 (nat_lit 1)) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1575 D J c i m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 253514524902572851596731449289700)) (ec81416_5232_1_1699 D J c i m k)

private theorem ec81416_5232_1_1701 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_5232_1_108) (Nat.mul (nat_lit 1048576) ec81416_5232_1_631) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1590 D J c i m k (nat_lit 1048576) (ec81416_5232_1_1700 D J c i m k)

private theorem ec81416_5232_1_1702 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1317 D m k) (Nat.add ec81416_5232_1_464 ec81416_5232_1_328) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1317 D m k) ec81416_5232_1_464 ec81416_5232_1_328 Bool.true Bool.true (ec81416_5232_1_1330 D m k ec81416_5232_1_177 (ec81416_5232_1_1270 D m k) ec81416_5232_1_235 ec81416_5232_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1317 D m k) ec81416_5232_1_108 ec81416_5232_1_126 (nat_lit 24178516392292583473151993) (ec81416_5232_1_1319 D m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892607992)) (ec81416_5232_1_1433 D m k))) (ec81416_5232_1_1331 D m k (ec81416_5232_1_1231 D m k) ec81416_5232_1_221 (nat_lit 5) (ec81416_5232_1_1321 D m k ec81416_5232_1_20 (ec81416_5232_1_1231 D m k) ec81416_5232_1_291 (ec81416_5232_1_1323 D m k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 96714065569170333892608032) ec81416_5232_1_231 (ec81416_5232_1_1379 D m k) (Nat.add ec81416_5232_1_454 ec81416_5232_1_863) ec81416_5232_1_177 (ec81416_5232_1_1270 D m k) (Nat.mul (nat_lit 24178516392292583473151993) ec81416_5232_1_301) (Nat.mul (nat_lit 5) ec81416_5232_1_375) (ec81416_5232_1_1401 D m k ec81416_5232_1_108 ec81416_5232_1_301 (nat_lit 24178516392292583473151993) (ec81416_5232_1_1392 D m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892608032)) (ec81416_5232_1_1596 D m k))) (ec81416_5232_1_1397 D m k (ec81416_5232_1_1231 D m k) ec81416_5232_1_375 (nat_lit 5) (ec81416_5232_1_1387 D m k ec81416_5232_1_13 (ec81416_5232_1_1231 D m k) ec81416_5232_1_290 (ec81416_5232_1_1593 D m k))) (nat_lit 0) ((by decide +kernel)) (ec81416_5232_1_1399 D m k ec81416_5232_1_454 ec81416_5232_1_863 Bool.false Bool.true (ec81416_5232_1_1405 D m k ec81416_5232_1_434 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1386 D m k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1182 D m) (nat_lit 0) ec81416_5232_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1386 D m k)) (ec81416_5232_1_1392 D m k ec81416_5232_1_57 (ec81416_5232_1_1182 D m) (ec81416_5232_1_1282 D m k) (ec81416_5232_1_1522 D m k)) (ec81416_5232_1_1614 D J c i genericMarker m a))) (ec81416_5232_1_1399 D m k ec81416_5232_1_549 ec81416_5232_1_711 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1386 D m k) ec81416_5232_1_177 (ec81416_5232_1_1174 k) ec81416_5232_1_372 ec81416_5232_1_440 (ec81416_5232_1_1397 D m k ec81416_5232_1_108 ec81416_5232_1_260 (nat_lit 24178516392292583473151993) (ec81416_5232_1_1387 D m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892608032)) (ec81416_5232_1_1596 D m k))) (ec81416_5232_1_1401 D m k (ec81416_5232_1_1147 k) ec81416_5232_1_412 (nat_lit 5) (ec81416_5232_1_1392 D m k ec81416_5232_1_137 (ec81416_5232_1_1147 k) (ec81416_5232_1_1363 D m k) (ec81416_5232_1_1394 D m k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 193428131138340667785216064) ec81416_5232_1_129 (ec81416_5232_1_1273 k) (Nat.add ec81416_5232_1_508 ec81416_5232_1_518) ec81416_5232_1_177 (ec81416_5232_1_1174 k) (Nat.mul (nat_lit 24178516392292583473151993) ec81416_5232_1_198) (Nat.mul (nat_lit 5) ec81416_5232_1_349) (ec81416_5232_1_1315 k ec81416_5232_1_108 ec81416_5232_1_198 (nat_lit 24178516392292583473151993) (ec81416_5232_1_1300 k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131138340667785216064)) (ec81416_5232_1_1452 k))) (ec81416_5232_1_1306 k (ec81416_5232_1_1147 k) ec81416_5232_1_349 (nat_lit 5) (ec81416_5232_1_1293 k ec81416_5232_1_85 (ec81416_5232_1_1147 k) (ec81416_5232_1_1175 k) (ec81416_5232_1_1296 k))) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1304 k) ec81416_5232_1_508 ec81416_5232_1_518 Bool.true Bool.false (ec81416_5232_1_1311 k ec81416_5232_1_487 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1304 k) ec81416_5232_1_177 (ec81416_5232_1_1156 k) ec81416_5232_1_304 ec81416_5232_1_359 (ec81416_5232_1_1306 k ec81416_5232_1_108 ec81416_5232_1_232 (nat_lit 24178516392292583473151993) (ec81416_5232_1_1293 k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131138340667785216064)) (ec81416_5232_1_1452 k))) (ec81416_5232_1_1315 k (ec81416_5232_1_1118 k) ec81416_5232_1_294 (nat_lit 10) (ec81416_5232_1_1300 k ec81416_5232_1_40 (ec81416_5232_1_1118 k) ec81416_5232_1_312 (ec81416_5232_1_1418 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 96714065569170333892608120) ec81416_5232_1_234 (ec81416_5232_1_1305 k) (Nat.add ec81416_5232_1_546 ec81416_5232_1_861) ec81416_5232_1_177 (ec81416_5232_1_1156 k) (Nat.mul (nat_lit 24178516392292583473151993) ec81416_5232_1_275) (Nat.mul (nat_lit 10) ec81416_5232_1_355) (ec81416_5232_1_1352 k (nat_lit 24178516392292583473151993) (ec81416_5232_1_1572 k)) (ec81416_5232_1_1343 k (ec81416_5232_1_1118 k) ec81416_5232_1_355 (nat_lit 10) (ec81416_5232_1_1333 k ec81416_5232_1_0 (ec81416_5232_1_1118 k) ec81416_5232_1_309 (ec81416_5232_1_1476 k))) (nat_lit 0) ((by decide +kernel)) (ec81416_5232_1_1335 k ec81416_5232_1_546 ec81416_5232_1_861 Bool.true Bool.true (ec81416_5232_1_1342 k ec81416_5232_1_111 ec81416_5232_1_176 ec81416_5232_1_447 ec81416_5232_1_381 (ec81416_5232_1_1343 k ec81416_5232_1_51 ec81416_5232_1_426 (nat_lit 10) (ec81416_5232_1_1333 k ec81416_5232_1_120 ec81416_5232_1_51 (ec81416_5232_1_1251 k) (ec81416_5232_1_1325 k))) (ec81416_5232_1_1352 k (nat_lit 7) (ec81416_5232_1_1572 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec81416_5232_1_131 ec81416_5232_1_695 (Nat.add ec81416_5232_1_488 ec81416_5232_1_505) ec81416_5232_1_111 ec81416_5232_1_176 (Nat.mul (nat_lit 10) ec81416_5232_1_350) (Nat.mul (nat_lit 7) ec81416_5232_1_218) (ec81416_5232_1_777 ec81416_5232_1_51 ec81416_5232_1_350 (nat_lit 10) (ec81416_5232_1_763 ec81416_5232_1_66 ec81416_5232_1_51 ec81416_5232_1_593 ec81416_5232_1_774)) (ec81416_5232_1_778 ec81416_5232_1_108 ec81416_5232_1_218 (nat_lit 7) (ec81416_5232_1_772 (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_5232_1_1061)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_5232_1_767 ec81416_5232_1_488 ec81416_5232_1_505 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_5232_1_767 ec81416_5232_1_465 ec81416_5232_1_176 ec81416_5232_1_356 ec81416_5232_1_292 (ec81416_5232_1_778 ec81416_5232_1_455 ec81416_5232_1_278 (nat_lit 10) (ec81416_5232_1_772 ec81416_5232_1_25 ec81416_5232_1_455 ec81416_5232_1_258 ec81416_5232_1_1020)) (ec81416_5232_1_777 ec81416_5232_1_108 ec81416_5232_1_227 (nat_lit 7) (ec81416_5232_1_763 (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_5232_1_1061)) ec81416_5232_1_1110) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_5232_1_767 ec81416_5232_1_483 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec81416_5232_1_767 ec81416_5232_1_51 ec81416_5232_1_455 ec81416_5232_1_378 ec81416_5232_1_303 (ec81416_5232_1_772 ec81416_5232_1_66 ec81416_5232_1_51 ec81416_5232_1_593 ec81416_5232_1_774) (ec81416_5232_1_763 ec81416_5232_1_25 ec81416_5232_1_455 ec81416_5232_1_258 ec81416_5232_1_1020) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (ec81416_5232_1_1335 k ec81416_5232_1_541 ec81416_5232_1_710 Bool.true Bool.false (ec81416_5232_1_1341 k ec81416_5232_1_513 Bool.true (nat_lit 9) (ec81416_5232_1_1342 k ec81416_5232_1_164 (ec81416_5232_1_1132 k) ec81416_5232_1_358 ec81416_5232_1_401 (ec81416_5232_1_1343 k ec81416_5232_1_108 ec81416_5232_1_320 (nat_lit 2417851639229258347315200) (ec81416_5232_1_1333 k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96714065569170333892608120)) (ec81416_5232_1_1526 k))) (ec81416_5232_1_1329 k ec81416_5232_1_84 (ec81416_5232_1_1132 k) (ec81416_5232_1_1170 k) (ec81416_5232_1_1438 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_5232_1_164 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1132 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9671406556917033389260812) ec81416_5232_1_180 (ec81416_5232_1_1332 i m) (Nat.add ec81416_5232_1_419 ec81416_5232_1_854) ec81416_5232_1_164 (ec81416_5232_1_1173 i m) (Nat.mul (nat_lit 2417851639229258347315200) ec81416_5232_1_296) (ec81416_5232_1_247 ec81416_5232_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1350 i m) ec81416_5232_1_108 ec81416_5232_1_296 (nat_lit 2417851639229258347315200) (ec81416_5232_1_1357 i m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033389260812)) (ec81416_5232_1_1554 i m))) (ec81416_5232_1_1354 i m ec81416_5232_1_2 (ec81416_5232_1_1173 i m) ec81416_5232_1_281 (ec81416_5232_1_1500 i m)) (nat_lit 0) ((by decide +kernel)) (ec81416_5232_1_1359 i m ec81416_5232_1_419 ec81416_5232_1_854 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1350 i m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1121 m) (nat_lit 0) ec81416_5232_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1350 i m)) (ec81416_5232_1_1357 i m ec81416_5232_1_68 (ec81416_5232_1_1121 m) (ec81416_5232_1_1197 i m) (ec81416_5232_1_1445 i m)) (ec81416_5232_1_1529 D J c i genericMarker m a)) (ec81416_5232_1_1359 i m ec81416_5232_1_534 ec81416_5232_1_688 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1350 i m) ec81416_5232_1_164 (ec81416_5232_1_1151 i) ec81416_5232_1_348 ec81416_5232_1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1350 i m) ec81416_5232_1_108 ec81416_5232_1_280 (nat_lit 2417851639229258347315200) (ec81416_5232_1_1354 i m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033389260812)) (ec81416_5232_1_1554 i m))) (ec81416_5232_1_1357 i m ec81416_5232_1_114 (ec81416_5232_1_1151 i) (ec81416_5232_1_1230 i m) (ec81416_5232_1_1356 i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9671406556917033389260812) ec81416_5232_1_114 (ec81416_5232_1_1207 i) (Nat.add ec81416_5232_1_504 ec81416_5232_1_501) ec81416_5232_1_164 (ec81416_5232_1_1151 i) (Nat.mul (nat_lit 2417851639229258347315200) ec81416_5232_1_181) (ec81416_5232_1_169 ec81416_5232_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1244 i) ec81416_5232_1_108 ec81416_5232_1_181 (nat_lit 2417851639229258347315200) (ec81416_5232_1_1237 i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033389260812)) (ec81416_5232_1_1440 i))) (ec81416_5232_1_1247 i ec81416_5232_1_2 (ec81416_5232_1_1151 i) ec81416_5232_1_281 (ec81416_5232_1_1389 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1244 i) ec81416_5232_1_504 ec81416_5232_1_501 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1244 i) ec81416_5232_1_480 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1244 i) ec81416_5232_1_179 (ec81416_5232_1_1124 i) ec81416_5232_1_264 ec81416_5232_1_363 (ec81416_5232_1_1271 i ec81416_5232_1_108 ec81416_5232_1_183 (nat_lit 1208925819614629173657600) (ec81416_5232_1_1247 i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671406556917033389260812)) (ec81416_5232_1_1440 i))) (ec81416_5232_1_1237 i ec81416_5232_1_68 (ec81416_5232_1_1124 i) (ec81416_5232_1_1169 i) (ec81416_5232_1_1256 i)) (ec81416_5232_1_204 (ec81416_5232_1_1212 i) ec81416_5232_1_820 ec81416_5232_1_179 (ec81416_5232_1_1124 i) ec81416_5232_1_308 ec81416_5232_1_284 (ec81416_5232_1_1268 i (nat_lit 1208925819614629173657600) (ec81416_5232_1_1447 i)) (ec81416_5232_1_1223 i ec81416_5232_1_3 (ec81416_5232_1_1124 i) ec81416_5232_1_310 (ec81416_5232_1_1375 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1226 i) ec81416_5232_1_502 ec81416_5232_1_602 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1226 i) ec81416_5232_1_490 Bool.true (nat_lit 65535) (ec81416_5232_1_1236 i ec81416_5232_1_160 (ec81416_5232_1_1149 i) ec81416_5232_1_299 ec81416_5232_1_364 (ec81416_5232_1_1235 i ec81416_5232_1_108 ec81416_5232_1_236 (nat_lit 18446744073709551616) (ec81416_5232_1_1223 i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec81416_5232_1_1425 i))) (ec81416_5232_1_1228 i ec81416_5232_1_54 (ec81416_5232_1_1149 i) (ec81416_5232_1_1155 i) (ec81416_5232_1_1216 i)) (ec81416_5232_1_1634 D J c i genericMarker))) (ec81416_5232_1_1236 i (ec81416_5232_1_1179 i) (ec81416_5232_1_1159 i) ec81416_5232_1_385 ec81416_5232_1_471 (ec81416_5232_1_1235 i (ec81416_5232_1_1149 i) ec81416_5232_1_360 (nat_lit 65536) (ec81416_5232_1_1223 i ec81416_5232_1_54 (ec81416_5232_1_1149 i) (ec81416_5232_1_1155 i) (ec81416_5232_1_1216 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1226 i) (ec81416_5232_1_1124 i) ec81416_5232_1_151 ec81416_5232_1_307 ec81416_5232_1_265 (ec81416_5232_1_1228 i ec81416_5232_1_3 (ec81416_5232_1_1124 i) ec81416_5232_1_310 (ec81416_5232_1_1375 i)) (ec81416_5232_1_1268 i (nat_lit 1048576) (ec81416_5232_1_1447 i))) (ec81416_5232_1_1435 D J c i genericMarker)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1244 i) (ec81416_5232_1_1148 i) (ec81416_5232_1_1151 i) ec81416_5232_1_393 ec81416_5232_1_269 (ec81416_5232_1_1271 i (ec81416_5232_1_1124 i) ec81416_5232_1_345 (nat_lit 2) (ec81416_5232_1_1247 i ec81416_5232_1_68 (ec81416_5232_1_1124 i) (ec81416_5232_1_1169 i) (ec81416_5232_1_1256 i))) (ec81416_5232_1_1237 i ec81416_5232_1_2 (ec81416_5232_1_1151 i) ec81416_5232_1_281 (ec81416_5232_1_1389 i)) (ec81416_5232_1_1191 i))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1350 i m) (ec81416_5232_1_1192 i m) (ec81416_5232_1_1173 i m) ec81416_5232_1_542 ec81416_5232_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_5232_1_1350 i m) (ec81416_5232_1_1121 m) (ec81416_5232_1_1151 i) ec81416_5232_1_397 ec81416_5232_1_411 (ec81416_5232_1_1354 i m ec81416_5232_1_68 (ec81416_5232_1_1121 m) (ec81416_5232_1_1197 i m) (ec81416_5232_1_1445 i m)) (ec81416_5232_1_1354 i m ec81416_5232_1_114 (ec81416_5232_1_1151 i) (ec81416_5232_1_1230 i m) (ec81416_5232_1_1356 i m))) (ec81416_5232_1_1357 i m ec81416_5232_1_2 (ec81416_5232_1_1173 i m) ec81416_5232_1_281 (ec81416_5232_1_1500 i m)) (ec81416_5232_1_1527 D J c i genericMarker m a))))) (ec81416_5232_1_1524 D J c i genericMarker m k a a_1)))) (ec81416_5232_1_1341 k ec81416_5232_1_682 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_5232_1_1326 k) (ec81416_5232_1_1132 k) (ec81416_5232_1_1153 k) ec81416_5232_1_386 ec81416_5232_1_536 (ec81416_5232_1_1333 k ec81416_5232_1_84 (ec81416_5232_1_1132 k) (ec81416_5232_1_1170 k) (ec81416_5232_1_1438 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1326 k) (ec81416_5232_1_1118 k) ec81416_5232_1_51 ec81416_5232_1_353 ec81416_5232_1_428 (ec81416_5232_1_1329 k ec81416_5232_1_0 (ec81416_5232_1_1118 k) ec81416_5232_1_309 (ec81416_5232_1_1476 k)) (ec81416_5232_1_1329 k ec81416_5232_1_120 ec81416_5232_1_51 (ec81416_5232_1_1251 k) (ec81416_5232_1_1325 k))) (ec81416_5232_1_1607 D J c i genericMarker m k a a_1)))))))) (ec81416_5232_1_1311 k ec81416_5232_1_500 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1304 k) (ec81416_5232_1_1157 k) (ec81416_5232_1_1147 k) ec81416_5232_1_369 ec81416_5232_1_362 (ec81416_5232_1_1306 k (ec81416_5232_1_1118 k) ec81416_5232_1_317 (nat_lit 2) (ec81416_5232_1_1293 k ec81416_5232_1_40 (ec81416_5232_1_1118 k) ec81416_5232_1_312 (ec81416_5232_1_1418 k))) (ec81416_5232_1_1300 k ec81416_5232_1_85 (ec81416_5232_1_1147 k) (ec81416_5232_1_1175 k) (ec81416_5232_1_1296 k)) (ec81416_5232_1_1190 k)))))) (ec81416_5232_1_1405 D m k ec81416_5232_1_684 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1386 D m k) (ec81416_5232_1_1239 D m k) (ec81416_5232_1_1231 D m k) ec81416_5232_1_561 ec81416_5232_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_5232_1_1386 D m k) (ec81416_5232_1_1182 D m) (ec81416_5232_1_1147 k) ec81416_5232_1_404 ec81416_5232_1_424 (ec81416_5232_1_1387 D m k ec81416_5232_1_57 (ec81416_5232_1_1182 D m) (ec81416_5232_1_1282 D m k) (ec81416_5232_1_1522 D m k)) (ec81416_5232_1_1387 D m k ec81416_5232_1_137 (ec81416_5232_1_1147 k) (ec81416_5232_1_1363 D m k) (ec81416_5232_1_1394 D m k))) (ec81416_5232_1_1392 D m k ec81416_5232_1_13 (ec81416_5232_1_1231 D m k) ec81416_5232_1_290 (ec81416_5232_1_1593 D m k)) (ec81416_5232_1_1233 D m k))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1317 D m k) ec81416_5232_1_185 Bool.true (nat_lit 24178424158572214925393912) (ec81416_5232_1_1330 D m k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1317 D m k)) (ec81416_5232_1_1460 D m k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_5232_1_1703 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_1043 ec81416_5232_1_898) (Bool.or Bool.false Bool.true) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_1043 ec81416_5232_1_898 Bool.false Bool.true (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_1041 Bool.false (nat_lit 26214399) (ec81416_5232_1_1551 D J c i m k (ec81416_5232_1_1168 c k) (ec81416_5232_1_1152 c k) ec81416_5232_1_988 ec81416_5232_1_803 (ec81416_5232_1_1549 D J c i m k (ec81416_5232_1_26 c) (ec81416_5232_1_1118 k) ec81416_5232_1_818 ec81416_5232_1_830 (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_523 (ec81416_5232_1_26 c) (ec81416_5232_1_1528 D J c i m k) (ec81416_5232_1_1600 D J c i m k)) (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_551 (ec81416_5232_1_1118 k) (ec81416_5232_1_1533 D J c i m k) (ec81416_5232_1_1539 D J c i m k))) (ec81416_5232_1_1537 D J c i m k ec81416_5232_1_509 (ec81416_5232_1_1152 c k) (ec81416_5232_1_1520 D J c i m k) (ec81416_5232_1_1612 D J c i m k)) (ec81416_5232_1_1606 D J c hc i genericMarker m k a a_1))) (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_890 Bool.true (nat_lit 3435972198399) (ec81416_5232_1_1550 D J c i m k ec81416_5232_1_160 (ec81416_5232_1_1149 i) ec81416_5232_1_616 ec81416_5232_1_773 (ec81416_5232_1_1546 D J c i m k ec81416_5232_1_108 ec81416_5232_1_594 (nat_lit 18446744073709551616) (ec81416_5232_1_1540 D J c i m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 253529999153063918850168632116900)) (ec81416_5232_1_1689 D J c i m k))) (ec81416_5232_1_1537 D J c i m k ec81416_5232_1_458 (ec81416_5232_1_1149 i) (ec81416_5232_1_1466 D J c i m k) (ec81416_5232_1_1643 D J c i m k)) (ec81416_5232_1_1634 D J c i genericMarker)))

private theorem ec81416_5232_1_1704 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) ec81416_5232_1_1070 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_1075 ec81416_5232_1_1070) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_1075 ec81416_5232_1_1070 Bool.true Bool.false (ec81416_5232_1_1703 D J c hc i genericMarker m k a a_1)

private theorem ec81416_5232_1_1705 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @LT.lt Real Real.instLT ec81416_5232_1_160 (ec81416_5232_1_1231 D m k) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 96714065569170333892607992) ec81416_5232_1_79 (ec81416_5232_1_1286 D m k) (Nat.add ec81416_5232_1_464 ec81416_5232_1_328) ec81416_5232_1_160 (ec81416_5232_1_1231 D m k) (Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_119) (ec81416_5232_1_91 ec81416_5232_1_20) (ec81416_5232_1_1331 D m k ec81416_5232_1_108 ec81416_5232_1_119 (nat_lit 18446744073709551616) (ec81416_5232_1_1460 D m k)) (ec81416_5232_1_1319 D m k ec81416_5232_1_20 (ec81416_5232_1_1231 D m k) ec81416_5232_1_291 (ec81416_5232_1_1323 D m k)) (nat_lit 4) ((by decide +kernel)) (ec81416_5232_1_1702 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1706 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec81416_5232_1_108) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_5232_1_1231 D m k)) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_324 (ec81416_5232_1_1231 D m k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec81416_5232_1_1705 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1707 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_1042 ec81416_5232_1_899) (Bool.or Bool.false Bool.true) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1561 D J c i m k ec81416_5232_1_1042 ec81416_5232_1_899 Bool.false Bool.true (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_1040 Bool.false (nat_lit 26214399) (ec81416_5232_1_1566 D J c i m k (ec81416_5232_1_1168 c k) (ec81416_5232_1_1152 c k) ec81416_5232_1_989 ec81416_5232_1_809 (ec81416_5232_1_1567 D J c i m k (ec81416_5232_1_26 c) (ec81416_5232_1_1118 k) ec81416_5232_1_816 ec81416_5232_1_825 (ec81416_5232_1_1556 D J c i m k ec81416_5232_1_533 (ec81416_5232_1_26 c) (ec81416_5232_1_1531 D J c i m k) (ec81416_5232_1_1601 D J c i m k)) (ec81416_5232_1_1556 D J c i m k ec81416_5232_1_558 (ec81416_5232_1_1118 k) (ec81416_5232_1_1535 D J c i m k) (ec81416_5232_1_1557 D J c i m k))) (ec81416_5232_1_1553 D J c i m k ec81416_5232_1_516 (ec81416_5232_1_1152 c k) (ec81416_5232_1_1523 D J c i m k) (ec81416_5232_1_1613 D J c i m k)) (ec81416_5232_1_1606 D J c hc i genericMarker m k a a_1))) (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_889 Bool.true (nat_lit 2576978739199) (ec81416_5232_1_1562 D J c i m k ec81416_5232_1_160 (ec81416_5232_1_1149 i) ec81416_5232_1_608 ec81416_5232_1_769 (ec81416_5232_1_1568 D J c i m k ec81416_5232_1_108 ec81416_5232_1_590 (nat_lit 18446744073709551616) (ec81416_5232_1_1556 D J c i m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 190147469141652448771897602867300)) (ec81416_5232_1_1690 D J c i m k))) (ec81416_5232_1_1553 D J c i m k ec81416_5232_1_459 (ec81416_5232_1_1149 i) (ec81416_5232_1_1467 D J c i m k) (ec81416_5232_1_1645 D J c i m k)) (ec81416_5232_1_1634 D J c i genericMarker)))

private theorem ec81416_5232_1_1708 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add ec81416_5232_1_1049 ec81416_5232_1_1033) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) ↦ ec81416_5232_1_1516 D J c i m ec81416_5232_1_1049 ec81416_5232_1_1033 Bool.true Bool.false (ec81416_5232_1_1516 D J c i m ec81416_5232_1_912 ec81416_5232_1_934 Bool.true Bool.false (ec81416_5232_1_1509 D J c i m ec81416_5232_1_894 Bool.true (nat_lit 11468799) (ec81416_5232_1_1510 D J c i m (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1172 i) ec81416_5232_1_677 ec81416_5232_1_719 (ec81416_5232_1_1507 D J c i m ec81416_5232_1_415 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1431 D m) (ec81416_5232_1_1627 D J c i m)) (ec81416_5232_1_1503 D J c i m ec81416_5232_1_461 (ec81416_5232_1_1172 i) (ec81416_5232_1_1450 D J c i m) (ec81416_5232_1_1615 D J c i m)) (ec81416_5232_1_1437 D J c i genericMarker))) (ec81416_5232_1_1509 D J c i m ec81416_5232_1_926 Bool.false (nat_lit 83886079999) (ec81416_5232_1_1515 D J c i m (ec81416_5232_1_1150 J i) (ec81416_5232_1_1164 J i) ec81416_5232_1_742 ec81416_5232_1_754 (ec81416_5232_1_1507 D J c i m ec81416_5232_1_475 (ec81416_5232_1_1150 J i) (ec81416_5232_1_1465 D J c i m) (ec81416_5232_1_1608 D J c i m)) (ec81416_5232_1_1503 D J c i m ec81416_5232_1_482 (ec81416_5232_1_1164 J i) (ec81416_5232_1_1471 D J c i m) (ec81416_5232_1_1599 D J c i m)) (ec81416_5232_1_1161 J i)))) (ec81416_5232_1_1516 D J c i m ec81416_5232_1_892 ec81416_5232_1_880 Bool.false Bool.false (ec81416_5232_1_1509 D J c i m ec81416_5232_1_888 Bool.false (nat_lit 838860799) (ec81416_5232_1_1515 D J c i m (ec81416_5232_1_1154 m) (ec81416_5232_1_1160 m) ec81416_5232_1_574 ec81416_5232_1_787 (ec81416_5232_1_1507 D J c i m ec81416_5232_1_63 (ec81416_5232_1_1154 m) ec81416_5232_1_598 (ec81416_5232_1_1655 D J c i m)) (ec81416_5232_1_1511 D J c i m (ec81416_5232_1_1121 m) ec81416_5232_1_775 (nat_lit 100) (ec81416_5232_1_1503 D J c i m ec81416_5232_1_498 (ec81416_5232_1_1121 m) (ec81416_5232_1_1494 D J c i m) (ec81416_5232_1_1504 D J c i m))) (ec81416_5232_1_1189 m))) (ec81416_5232_1_1509 D J c i m ec81416_5232_1_869 Bool.false (nat_lit 11468799) (ec81416_5232_1_1514 D J c i m (ec81416_5232_1_101 D) (ec81416_5232_1_1126 D J c) ec81416_5232_1_612 ec81416_5232_1_686 (ec81416_5232_1_1513 D J c i m (ec81416_5232_1_48 D) ec81416_5232_1_588 (nat_lit 1048576) (ec81416_5232_1_1507 D J c i m ec81416_5232_1_121 (ec81416_5232_1_48 D) (ec81416_5232_1_1199 m) (ec81416_5232_1_1650 D J c i m))) (ec81416_5232_1_1503 D J c i m ec81416_5232_1_415 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1431 D m) (ec81416_5232_1_1627 D J c i m)) (ec81416_5232_1_1127 D J c))))

private theorem ec81416_5232_1_1709 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) ec81416_5232_1_1068 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_1074 ec81416_5232_1_1068) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1561 D J c i m k ec81416_5232_1_1074 ec81416_5232_1_1068 Bool.true Bool.false (ec81416_5232_1_1707 D J c hc i genericMarker m k a a_1)

private theorem ec81416_5232_1_1710 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) (Nat.add ec81416_5232_1_532 ec81416_5232_1_416) Bool.true :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1346 D m k ec81416_5232_1_540 (ec81416_5232_1_1267 D m k) ec81416_5232_1_532 ec81416_5232_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_5232_1_1334 D m k) ec81416_5232_1_163 ec81416_5232_1_476 ec81416_5232_1_374 ec81416_5232_1_413 (ec81416_5232_1_1336 D m k ec81416_5232_1_5 ec81416_5232_1_163 ec81416_5232_1_276 (ec81416_5232_1_1470 D m k)) (ec81416_5232_1_1344 D m k ec81416_5232_1_455 ec81416_5232_1_384 (nat_lit 64) (ec81416_5232_1_1336 D m k ec81416_5232_1_76 ec81416_5232_1_455 ec81416_5232_1_478 (ec81416_5232_1_1441 D m k)))) (ec81416_5232_1_1340 D m k ec81416_5232_1_124 (ec81416_5232_1_1267 D m k) ec81416_5232_1_733 (ec81416_5232_1_1337 D m k)) (ec81416_5232_1_1706 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1711 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) (Nat.mul (Nat.succ (nat_lit 99)) ec81416_5232_1_704) Bool.true :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1349 D m k ec81416_5232_1_704 Bool.true (nat_lit 99) (ec81416_5232_1_1710 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1712 :
    ∀ (D J : Nat) (c i m k : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_1185 D m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1162 D m) ec81416_5232_1_151) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_659 ec81416_5232_1_853) Bool.true :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1550 D J c i m k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_1185 D m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1162 D m) ec81416_5232_1_151) ec81416_5232_1_659 ec81416_5232_1_853 (ec81416_5232_1_1546 D J c i m k (ec81416_5232_1_1185 D m) ec81416_5232_1_642 (nat_lit 65536) (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_127 (ec81416_5232_1_1185 D m) (ec81416_5232_1_1347 D m) (ec81416_5232_1_1679 D J c i m k))) (ec81416_5232_1_1544 D J c i m k (ec81416_5232_1_1162 D m) ec81416_5232_1_151 ec81416_5232_1_603 ec81416_5232_1_618 (ec81416_5232_1_1537 D J c i m k ec81416_5232_1_42 (ec81416_5232_1_1162 D m) ec81416_5232_1_313 (ec81416_5232_1_1685 D J c i m k)) (ec81416_5232_1_1695 D J c i m k))

private theorem ec81416_5232_1_1713 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) (Nat.add ec81416_5232_1_566 ec81416_5232_1_732) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1345 D m k ec81416_5232_1_566 ec81416_5232_1_732 Bool.true Bool.true (ec81416_5232_1_1349 D m k ec81416_5232_1_530 Bool.true (nat_lit 63) (ec81416_5232_1_1346 D m k ec81416_5232_1_178 ec81416_5232_1_470 ec81416_5232_1_340 ec81416_5232_1_422 (ec81416_5232_1_1344 D m k ec81416_5232_1_108 ec81416_5232_1_256 (nat_lit 69) (ec81416_5232_1_1336 D m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44064)) (ec81416_5232_1_1519 D m k))) (ec81416_5232_1_1348 D m k ec81416_5232_1_455 ec81416_5232_1_396 (nat_lit 100) (ec81416_5232_1_1340 D m k ec81416_5232_1_76 ec81416_5232_1_455 ec81416_5232_1_478 (ec81416_5232_1_1441 D m k))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec81416_5232_1_1711 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1714 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_879 ec81416_5232_1_960) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_879 ec81416_5232_1_960 Bool.true Bool.false (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_870 Bool.true (nat_lit 524287) (ec81416_5232_1_1550 D J c i m k ec81416_5232_1_470 ec81416_5232_1_154 ec81416_5232_1_690 ec81416_5232_1_610 (ec81416_5232_1_1546 D J c i m k ec81416_5232_1_455 ec81416_5232_1_666 (nat_lit 100) (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_196 ec81416_5232_1_455 (ec81416_5232_1_1374 D m) (ec81416_5232_1_1675 D J c i m k))) (ec81416_5232_1_1555 D J c i m k (nat_lit 70) (ec81416_5232_1_1692 D J c i m k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_947 Bool.false (nat_lit 26214399) (ec81416_5232_1_1551 D J c i m k (ec81416_5232_1_1148 i) (ec81416_5232_1_1151 i) ec81416_5232_1_750 ec81416_5232_1_794 (ec81416_5232_1_1546 D J c i m k (ec81416_5232_1_1124 i) ec81416_5232_1_740 (nat_lit 2) (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_433 (ec81416_5232_1_1124 i) (ec81416_5232_1_1449 D J c m k) (ec81416_5232_1_1659 D J c i m k))) (ec81416_5232_1_1537 D J c i m k ec81416_5232_1_497 (ec81416_5232_1_1151 i) (ec81416_5232_1_1501 D J c i m k) (ec81416_5232_1_1619 D J c i m k)) (ec81416_5232_1_1191 i)))

private theorem ec81416_5232_1_1715 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1334 D m k) (Nat.add ec81416_5232_1_436 ec81416_5232_1_871) (Bool.or Bool.false Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1345 D m k ec81416_5232_1_436 ec81416_5232_1_871 Bool.false Bool.true (ec81416_5232_1_1349 D m k ec81416_5232_1_403 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1334 D m k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_163 (nat_lit 0) ec81416_5232_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1334 D m k)) (ec81416_5232_1_1340 D m k ec81416_5232_1_5 ec81416_5232_1_163 ec81416_5232_1_276 (ec81416_5232_1_1470 D m k)) ec81416_5232_1_331)) (ec81416_5232_1_1713 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1716 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_659 ec81416_5232_1_853) Bool.true :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1712 D J c i m k ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_1162 D m)).2.1 (ec81416_5232_1_1610 D J c i genericMarker m a))

private theorem ec81416_5232_1_1717 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_965 ec81416_5232_1_1038) (Bool.or Bool.false Bool.false) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_965 ec81416_5232_1_1038 Bool.false Bool.false (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_954 Bool.false (nat_lit 26212799) (ec81416_5232_1_1587 D J c i m k (ec81416_5232_1_1164 J i) (ec81416_5232_1_1150 J i) ec81416_5232_1_793 ec81416_5232_1_783 (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_456 (ec81416_5232_1_1164 J i) (ec81416_5232_1_1457 D J c i m k) (ec81416_5232_1_1665 D J c i m k)) (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_438 (ec81416_5232_1_1150 J i) (ec81416_5232_1_1446 D J c i m k) (ec81416_5232_1_1670 D J c i m k)) (ec81416_5232_1_1161 J i))) (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_1036 Bool.false (nat_lit 799) (ec81416_5232_1_1583 D J c i m k (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1239 D m k) ec81416_5232_1_672 ec81416_5232_1_1010 (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_60 (ec81416_5232_1_1231 D m k) ec81416_5232_1_585 (ec81416_5232_1_1696 D J c i m k)) (ec81416_5232_1_1579 D J c i m k (ec81416_5232_1_1182 D m) (ec81416_5232_1_1147 k) ec81416_5232_1_846 ec81416_5232_1_851 (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_576 (ec81416_5232_1_1182 D m) (ec81416_5232_1_1534 D J c i m k) (ec81416_5232_1_1602 D J c i m k)) (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_587 (ec81416_5232_1_1147 k) (ec81416_5232_1_1565 D J c i m k) (ec81416_5232_1_1576 D J c i m k))) (ec81416_5232_1_1233 D m k)))

private theorem ec81416_5232_1_1718 :
    ∀ (D J : Nat) (c i m k : Real), @LT.lt Real Real.instLT (ec81416_5232_1_1179 i) (ec81416_5232_1_1159 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_768 ec81416_5232_1_891) Bool.true :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1581 D J c i m k (ec81416_5232_1_1179 i) (ec81416_5232_1_1159 i) ec81416_5232_1_768 ec81416_5232_1_891 (ec81416_5232_1_1586 D J c i m k (ec81416_5232_1_1149 i) ec81416_5232_1_760 (nat_lit 65536) (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_388 (ec81416_5232_1_1149 i) (ec81416_5232_1_1430 D J c i m k) (ec81416_5232_1_1677 D J c i m k))) (ec81416_5232_1_1579 D J c i m k (ec81416_5232_1_1124 i) ec81416_5232_1_151 ec81416_5232_1_743 ec81416_5232_1_648 (ec81416_5232_1_1686 D J c i m k) (ec81416_5232_1_1701 D J c i m k))

private theorem ec81416_5232_1_1719 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.mul (Nat.succ (nat_lit 399)) ec81416_5232_1_973) Bool.true :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1545 D J c i m k ec81416_5232_1_973 Bool.true (nat_lit 399) (ec81416_5232_1_1716 D J c i genericMarker m k a)

private theorem ec81416_5232_1_1720 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_872 ec81416_5232_1_958) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1561 D J c i m k ec81416_5232_1_872 ec81416_5232_1_958 Bool.true Bool.false (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_866 Bool.true (nat_lit 524287) (ec81416_5232_1_1562 D J c i m k ec81416_5232_1_470 ec81416_5232_1_154 ec81416_5232_1_674 ec81416_5232_1_611 (ec81416_5232_1_1568 D J c i m k ec81416_5232_1_455 ec81416_5232_1_636 (nat_lit 100) (ec81416_5232_1_1556 D J c i m k ec81416_5232_1_122 ec81416_5232_1_455 (ec81416_5232_1_1360 D m) (ec81416_5232_1_1680 D J c i m k))) (ec81416_5232_1_1571 D J c i m k (nat_lit 70) (ec81416_5232_1_1693 D J c i m k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_945 Bool.false (nat_lit 26214399) (ec81416_5232_1_1566 D J c i m k (ec81416_5232_1_1148 i) (ec81416_5232_1_1151 i) ec81416_5232_1_753 ec81416_5232_1_800 (ec81416_5232_1_1568 D J c i m k (ec81416_5232_1_1124 i) ec81416_5232_1_747 (nat_lit 2) (ec81416_5232_1_1556 D J c i m k ec81416_5232_1_429 (ec81416_5232_1_1124 i) (ec81416_5232_1_1453 D J c m k) (ec81416_5232_1_1660 D J c i m k))) (ec81416_5232_1_1553 D J c i m k ec81416_5232_1_494 (ec81416_5232_1_1151 i) (ec81416_5232_1_1508 D J c i m k) (ec81416_5232_1_1622 D J c i m k)) (ec81416_5232_1_1191 i)))

private theorem ec81416_5232_1_1721 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_768 ec81416_5232_1_891) Bool.true :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1718 D J c i m k (ec81416_5232_1_1435 D J c i genericMarker)

private theorem ec81416_5232_1_1722 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @LT.lt Real Real.instLT ec81416_5232_1_165 (ec81416_5232_1_1284 D m k) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44064) ec81416_5232_1_200 (ec81416_5232_1_1316 D m k) (Nat.add ec81416_5232_1_436 ec81416_5232_1_871) ec81416_5232_1_165 (ec81416_5232_1_1284 D m k) (Nat.mul (nat_lit 1104) ec81416_5232_1_289) (Nat.mul (nat_lit 25) ec81416_5232_1_427) (ec81416_5232_1_1348 D m k ec81416_5232_1_108 ec81416_5232_1_289 (nat_lit 1104) (ec81416_5232_1_1340 D m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44064)) (ec81416_5232_1_1519 D m k))) (ec81416_5232_1_1344 D m k (ec81416_5232_1_1267 D m k) ec81416_5232_1_427 (nat_lit 25) (ec81416_5232_1_1336 D m k ec81416_5232_1_124 (ec81416_5232_1_1267 D m k) ec81416_5232_1_733 (ec81416_5232_1_1337 D m k))) (nat_lit 3) ((by decide +kernel)) (ec81416_5232_1_1715 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1723 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) ec81416_5232_1_1088 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1078 ec81416_5232_1_1088) (Bool.or Bool.false Bool.false) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_1078 ec81416_5232_1_1088 Bool.false Bool.false (ec81416_5232_1_1717 D J c i m k)

private theorem ec81416_5232_1_1724 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.mul (Nat.succ (nat_lit 52425574)) ec81416_5232_1_1015) Bool.true :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1584 D J c i m k ec81416_5232_1_1015 Bool.true (nat_lit 52425574) (ec81416_5232_1_1721 D J c i genericMarker m k)

private theorem ec81416_5232_1_1725 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) (Nat.add ec81416_5232_1_334 ec81416_5232_1_445) Bool.true :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1402 D m k ec81416_5232_1_165 (ec81416_5232_1_1284 D m k) ec81416_5232_1_334 ec81416_5232_1_445 (ec81416_5232_1_1404 D m k ec81416_5232_1_108 ec81416_5232_1_306 (nat_lit 1104) (ec81416_5232_1_1393 D m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47160)) (ec81416_5232_1_1595 D m k))) (ec81416_5232_1_1403 D m k (ec81416_5232_1_1267 D m k) ec81416_5232_1_425 (nat_lit 25) (ec81416_5232_1_1390 D m k ec81416_5232_1_146 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1298 D m) (ec81416_5232_1_1391 D m k))) (ec81416_5232_1_1722 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1726 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) (Nat.mul (Nat.succ (nat_lit 9)) ec81416_5232_1_552) Bool.true :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1400 D m k ec81416_5232_1_552 Bool.true (nat_lit 9) (ec81416_5232_1_1725 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1727 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) ec81416_5232_1_731 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) (Nat.add ec81416_5232_1_581 ec81416_5232_1_731) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1398 D m k ec81416_5232_1_581 ec81416_5232_1_731 Bool.true Bool.false (ec81416_5232_1_1726 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1728 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add ec81416_5232_1_992 ec81416_5232_1_935) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1516 D J c i m ec81416_5232_1_992 ec81416_5232_1_935 Bool.true Bool.true (ec81416_5232_1_1509 D J c i m ec81416_5232_1_990 Bool.true (nat_lit 174) (ec81416_5232_1_1510 D J c i m (ec81416_5232_1_1201 i) (ec81416_5232_1_1177 i) ec81416_5232_1_735 ec81416_5232_1_862 (ec81416_5232_1_1513 D J c i m (ec81416_5232_1_1172 i) ec81416_5232_1_721 (nat_lit 65536) (ec81416_5232_1_1507 D J c i m ec81416_5232_1_461 (ec81416_5232_1_1172 i) (ec81416_5232_1_1450 D J c i m) (ec81416_5232_1_1615 D J c i m))) (ec81416_5232_1_1512 D J c i m (ec81416_5232_1_1149 i) ec81416_5232_1_151 ec81416_5232_1_702 ec81416_5232_1_554 (ec81416_5232_1_1628 D J c i m) (ec81416_5232_1_1668 D J c i m)) (ec81416_5232_1_1456 D J c i genericMarker))) (ec81416_5232_1_1509 D J c i m ec81416_5232_1_930 Bool.true (nat_lit 183500799) (ec81416_5232_1_1510 D J c i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_1176 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1154 m) ec81416_5232_1_151) ec81416_5232_1_627 ec81416_5232_1_822 (ec81416_5232_1_1513 D J c i m (ec81416_5232_1_1176 m) ec81416_5232_1_606 (nat_lit 65536) (ec81416_5232_1_1507 D J c i m ec81416_5232_1_220 (ec81416_5232_1_1176 m) (ec81416_5232_1_1240 D m) (ec81416_5232_1_1646 D J c i m))) (ec81416_5232_1_1512 D J c i m (ec81416_5232_1_1154 m) ec81416_5232_1_151 ec81416_5232_1_571 ec81416_5232_1_554 (ec81416_5232_1_1657 D J c i m) (ec81416_5232_1_1668 D J c i m)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_1154 m)).2.1 (ec81416_5232_1_1609 D J c i genericMarker m a))))

private theorem ec81416_5232_1_1729 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_922 ec81416_5232_1_676) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_922 ec81416_5232_1_676 Bool.true Bool.true (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_914 Bool.true (nat_lit 24) (ec81416_5232_1_1581 D J c i m k (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1124 i) ec81416_5232_1_705 ec81416_5232_1_743 (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_208 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1355 D m k) (ec81416_5232_1_1691 D J c i m k)) (ec81416_5232_1_1686 D J c i m k) (ec81416_5232_1_1378 D J c i genericMarker))) (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_644 Bool.true (nat_lit 63378631225643212840774095340639) (ec81416_5232_1_1581 D J c i m k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_631 (ec81416_5232_1_1589 D J c i m k) (ec81416_5232_1_1700 D J c i m k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_5232_1_1730 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_878 ec81416_5232_1_909) (Bool.or Bool.false Bool.false) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1561 D J c i m k ec81416_5232_1_878 ec81416_5232_1_909 Bool.false Bool.false (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_868 Bool.false (nat_lit 26214399) (ec81416_5232_1_1570 D J c i m k (ec81416_5232_1_1185 D m) (ec81416_5232_1_1196 D m) ec81416_5232_1_625 ec81416_5232_1_670 (ec81416_5232_1_1556 D J c i m k ec81416_5232_1_53 (ec81416_5232_1_1185 D m) (ec81416_5232_1_1261 D m) (ec81416_5232_1_1683 D J c i m k)) (ec81416_5232_1_1553 D J c i m k ec81416_5232_1_192 (ec81416_5232_1_1196 D m) (ec81416_5232_1_1370 D m) (ec81416_5232_1_1676 D J c i m k)) (ec81416_5232_1_1183 D m).1)) (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_895 Bool.false (nat_lit 26214399) (ec81416_5232_1_1570 D J c i m k ec81416_5232_1_51 ec81416_5232_1_455 ec81416_5232_1_759 ec81416_5232_1_646 (ec81416_5232_1_1556 D J c i m k ec81416_5232_1_452 ec81416_5232_1_51 (ec81416_5232_1_1464 D J c i m k) (ec81416_5232_1_1653 D J c i m k)) (ec81416_5232_1_1684 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))

private theorem ec81416_5232_1_1731 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) ec81416_5232_1_1052 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1013 ec81416_5232_1_1052) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_1013 ec81416_5232_1_1052 Bool.true Bool.true (ec81416_5232_1_1729 D J c i genericMarker m k)

private theorem ec81416_5232_1_1732 :
    ∀ (D J : Nat) (c i m k : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_1267 D m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1231 D m k) ec81416_5232_1_151) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_736 ec81416_5232_1_874) Bool.true :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1581 D J c i m k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_1267 D m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1231 D m k) ec81416_5232_1_151) ec81416_5232_1_736 ec81416_5232_1_874 (ec81416_5232_1_1586 D J c i m k (ec81416_5232_1_1267 D m k) ec81416_5232_1_714 (nat_lit 65536) (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_267 (ec81416_5232_1_1267 D m k) (ec81416_5232_1_1373 D J c m k) (ec81416_5232_1_1687 D J c i m k))) (ec81416_5232_1_1579 D J c i m k (ec81416_5232_1_1231 D m k) ec81416_5232_1_151 ec81416_5232_1_662 ec81416_5232_1_648 (ec81416_5232_1_1698 D J c i m k) (ec81416_5232_1_1701 D J c i m k))

private theorem ec81416_5232_1_1733 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) ec81416_5232_1_1065 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_1034 ec81416_5232_1_1065) (Bool.or Bool.false Bool.true) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1561 D J c i m k ec81416_5232_1_1034 ec81416_5232_1_1065 Bool.false Bool.true (ec81416_5232_1_1730 D J c i m k)

private theorem ec81416_5232_1_1734 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_948 ec81416_5232_1_1018) (Bool.or Bool.false Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1561 D J c i m k ec81416_5232_1_948 ec81416_5232_1_1018 Bool.false Bool.true (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_941 Bool.false (nat_lit 24) (ec81416_5232_1_1563 D J c i m k (ec81416_5232_1_88 c) (ec81416_5232_1_1126 D J c) ec81416_5232_1_821 ec81416_5232_1_683 (ec81416_5232_1_1568 D J c i m k (ec81416_5232_1_52 c) ec81416_5232_1_813 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_5232_1_1559 D J c i m k) (ec81416_5232_1_26 c) ec81416_5232_1_813 (ec81416_5232_1_1553 D J c i m k ec81416_5232_1_533 (ec81416_5232_1_26 c) (ec81416_5232_1_1531 D J c i m k) (ec81416_5232_1_1601 D J c i m k)))) (ec81416_5232_1_1553 D J c i m k ec81416_5232_1_293 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1406 D m) (ec81416_5232_1_1673 D J c i m k)) (ec81416_5232_1_1130 D J c))) (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_1009 Bool.true (nat_lit 39321574) (ec81416_5232_1_1562 D J c i m k (ec81416_5232_1_1179 i) (ec81416_5232_1_1159 i) ec81416_5232_1_784 ec81416_5232_1_885 (ec81416_5232_1_1568 D J c i m k (ec81416_5232_1_1149 i) ec81416_5232_1_764 (nat_lit 65536) (ec81416_5232_1_1556 D J c i m k ec81416_5232_1_459 (ec81416_5232_1_1149 i) (ec81416_5232_1_1467 D J c i m k) (ec81416_5232_1_1645 D J c i m k))) (ec81416_5232_1_1564 D J c i m k (ec81416_5232_1_1124 i) ec81416_5232_1_151 ec81416_5232_1_737 ec81416_5232_1_609 (ec81416_5232_1_1667 D J c i m k) (ec81416_5232_1_1571 D J c i m k (nat_lit 1048576) (ec81416_5232_1_1693 D J c i m k))) (ec81416_5232_1_1435 D J c i genericMarker)))

private theorem ec81416_5232_1_1735 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_1017 ec81416_5232_1_1031) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_1017 ec81416_5232_1_1031 Bool.true Bool.false (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_1012 Bool.true (nat_lit 52428774) (ec81416_5232_1_1550 D J c i m k (ec81416_5232_1_1179 i) (ec81416_5232_1_1159 i) ec81416_5232_1_780 ec81416_5232_1_884 (ec81416_5232_1_1546 D J c i m k (ec81416_5232_1_1149 i) ec81416_5232_1_770 (nat_lit 65536) (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_458 (ec81416_5232_1_1149 i) (ec81416_5232_1_1466 D J c i m k) (ec81416_5232_1_1643 D J c i m k))) (ec81416_5232_1_1544 D J c i m k (ec81416_5232_1_1124 i) ec81416_5232_1_151 ec81416_5232_1_738 ec81416_5232_1_618 (ec81416_5232_1_1664 D J c i m k) (ec81416_5232_1_1695 D J c i m k)) (ec81416_5232_1_1435 D J c i genericMarker))) (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_1028 Bool.false (nat_lit 26214399) (ec81416_5232_1_1551 D J c i m k (ec81416_5232_1_1192 i m) (ec81416_5232_1_1173 i m) ec81416_5232_1_972 ec81416_5232_1_782 (ec81416_5232_1_1549 D J c i m k (ec81416_5232_1_1121 m) (ec81416_5232_1_1151 i) ec81416_5232_1_791 ec81416_5232_1_799 (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_481 (ec81416_5232_1_1121 m) (ec81416_5232_1_1495 D J c i m k) (ec81416_5232_1_1629 D J c i m k)) (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_497 (ec81416_5232_1_1151 i) (ec81416_5232_1_1501 D J c i m k) (ec81416_5232_1_1619 D J c i m k))) (ec81416_5232_1_1537 D J c i m k ec81416_5232_1_477 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1472 D J c i m k) (ec81416_5232_1_1636 D J c i m k)) (ec81416_5232_1_1527 D J c i genericMarker m a)))

private theorem ec81416_5232_1_1736 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1037 ec81416_5232_1_938) (Bool.or Bool.false Bool.false) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_1037 ec81416_5232_1_938 Bool.false Bool.false (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_1035 Bool.false (nat_lit 26212799) (ec81416_5232_1_1587 D J c i m k (ec81416_5232_1_1192 i m) (ec81416_5232_1_1173 i m) ec81416_5232_1_985 ec81416_5232_1_795 (ec81416_5232_1_1588 D J c i m k (ec81416_5232_1_1121 m) (ec81416_5232_1_1151 i) ec81416_5232_1_802 ec81416_5232_1_814 (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_489 (ec81416_5232_1_1121 m) (ec81416_5232_1_1490 D J c i m k) (ec81416_5232_1_1649 D J c i m k)) (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_496 (ec81416_5232_1_1151 i) (ec81416_5232_1_1496 D J c i m k) (ec81416_5232_1_1641 D J c i m k))) (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_469 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1468 D J c i m k) (ec81416_5232_1_1656 D J c i m k)) (ec81416_5232_1_1527 D J c i genericMarker m a))) (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_931 Bool.false (nat_lit 26212799) (ec81416_5232_1_1582 D J c i m k (ec81416_5232_1_1173 i m) (ec81416_5232_1_1132 k) ec81416_5232_1_798 ec81416_5232_1_679 (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_469 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1468 D J c i m k) (ec81416_5232_1_1656 D J c i m k)) (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_141 (ec81416_5232_1_1132 k) (ec81416_5232_1_1283 D m k) (ec81416_5232_1_1694 D J c i m k)) (ec81416_5232_1_1524 D J c i genericMarker m k a a_1)))

private theorem ec81416_5232_1_1737 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_1023 ec81416_5232_1_1060) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) ↦ ec81416_5232_1_1484 D J c i m ec81416_5232_1_1023 ec81416_5232_1_1060 Bool.true Bool.true (ec81416_5232_1_1484 D J c i m ec81416_5232_1_886 ec81416_5232_1_859 Bool.true Bool.false (ec81416_5232_1_1487 D J c i m ec81416_5232_1_881 Bool.true (nat_lit 107375820799) (ec81416_5232_1_1485 D J c i m (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1172 i) ec81416_5232_1_639 ec81416_5232_1_687 (ec81416_5232_1_1477 D J c i m ec81416_5232_1_402 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1410 D m) (ec81416_5232_1_1620 D J c i m)) (ec81416_5232_1_1481 D J c i m ec81416_5232_1_449 (ec81416_5232_1_1172 i) (ec81416_5232_1_1436 D J c i m) (ec81416_5232_1_1611 D J c i m)) (ec81416_5232_1_1437 D J c i genericMarker))) (ec81416_5232_1_1487 D J c i m ec81416_5232_1_855 Bool.false (nat_lit 107374182399) (ec81416_5232_1_1483 D J c i m (ec81416_5232_1_101 D) (ec81416_5232_1_1126 D J c) ec81416_5232_1_577 ec81416_5232_1_650 (ec81416_5232_1_1489 D J c i m (ec81416_5232_1_48 D) ec81416_5232_1_545 (nat_lit 1048576) (ec81416_5232_1_1477 D J c i m ec81416_5232_1_64 (ec81416_5232_1_48 D) ec81416_5232_1_586 (ec81416_5232_1_1640 D J c i m))) (ec81416_5232_1_1626 D J c i m) (ec81416_5232_1_1127 D J c)))) (ec81416_5232_1_1484 D J c i m ec81416_5232_1_993 ec81416_5232_1_927 Bool.true Bool.true (ec81416_5232_1_1487 D J c i m ec81416_5232_1_991 Bool.true (nat_lit 1717986918399) (ec81416_5232_1_1485 D J c i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_99 J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_49 J) ec81416_5232_1_151) ec81416_5232_1_761 ec81416_5232_1_857 (ec81416_5232_1_1489 D J c i m (ec81416_5232_1_99 J) ec81416_5232_1_746 (nat_lit 65536) (ec81416_5232_1_1477 D J c i m ec81416_5232_1_486 (ec81416_5232_1_99 J) (ec81416_5232_1_1469 D J c i m) (ec81416_5232_1_1480 D J c i m))) (ec81416_5232_1_1488 D J c i m (ec81416_5232_1_49 J) ec81416_5232_1_151 ec81416_5232_1_698 ec81416_5232_1_522 (ec81416_5232_1_1481 D J c i m ec81416_5232_1_463 (ec81416_5232_1_49 J) (ec81416_5232_1_1448 D J c i m) (ec81416_5232_1_1603 D J c i m)) (ec81416_5232_1_1654 D J c i m)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_49 J)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules J).1))) (ec81416_5232_1_1487 D J c i m ec81416_5232_1_923 Bool.true (nat_lit 112589990684262399) (ec81416_5232_1_1485 D J c i m (ec81416_5232_1_157 D) (ec81416_5232_1_352 D) ec81416_5232_1_623 ec81416_5232_1_808 (ec81416_5232_1_1489 D J c i m (ec81416_5232_1_109 D) ec81416_5232_1_607 (nat_lit 65536) (ec81416_5232_1_1477 D J c i m ec81416_5232_1_315 (ec81416_5232_1_109 D) (ec81416_5232_1_1361 D m) (ec81416_5232_1_1631 D J c i m))) (ec81416_5232_1_1488 D J c i m (ec81416_5232_1_48 D) ec81416_5232_1_151 ec81416_5232_1_547 ec81416_5232_1_522 (ec81416_5232_1_1481 D J c i m ec81416_5232_1_64 (ec81416_5232_1_48 D) ec81416_5232_1_586 (ec81416_5232_1_1640 D J c i m)) (ec81416_5232_1_1654 D J c i m)) (ec81416_5232_1_237 D))))

private theorem ec81416_5232_1_1738 :
    ∀ (D J : Nat) (c i m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_883 ec81416_5232_1_980) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_883 ec81416_5232_1_980 Bool.true Bool.false (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_875 Bool.true (nat_lit 262127) (ec81416_5232_1_1581 D J c i m k ec81416_5232_1_470 ec81416_5232_1_154 ec81416_5232_1_675 ec81416_5232_1_647 (ec81416_5232_1_1586 D J c i m k ec81416_5232_1_455 ec81416_5232_1_641 (nat_lit 100) (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_33 ec81416_5232_1_455 ec81416_5232_1_279 (ec81416_5232_1_1697 D J c i m k))) (ec81416_5232_1_1590 D J c i m k (nat_lit 70) (ec81416_5232_1_1700 D J c i m k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_974 Bool.false (nat_lit 26212799) (ec81416_5232_1_1587 D J c i m k (ec81416_5232_1_1150 J i) (ec81416_5232_1_1121 m) ec81416_5232_1_785 ec81416_5232_1_804 (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_438 (ec81416_5232_1_1150 J i) (ec81416_5232_1_1446 D J c i m k) (ec81416_5232_1_1670 D J c i m k)) (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_489 (ec81416_5232_1_1121 m) (ec81416_5232_1_1490 D J c i m k) (ec81416_5232_1_1649 D J c i m k)) (ec81416_5232_1_1171 J i m a)))

private theorem ec81416_5232_1_1739 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_975 ec81416_5232_1_1063) (Bool.or Bool.false Bool.false) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_975 ec81416_5232_1_1063 Bool.false Bool.false (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_961 Bool.false (nat_lit 26212799) (ec81416_5232_1_1587 D J c i m k (ec81416_5232_1_1148 i) (ec81416_5232_1_1151 i) ec81416_5232_1_751 ec81416_5232_1_815 (ec81416_5232_1_1586 D J c i m k (ec81416_5232_1_1124 i) ec81416_5232_1_745 (nat_lit 2) (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_335 (ec81416_5232_1_1124 i) (ec81416_5232_1_1416 D J c m k) (ec81416_5232_1_1681 D J c i m k))) (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_496 (ec81416_5232_1_1151 i) (ec81416_5232_1_1496 D J c i m k) (ec81416_5232_1_1641 D J c i m k)) (ec81416_5232_1_1191 i))) (ec81416_5232_1_1580 D J c i m k ec81416_5232_1_1016 ec81416_5232_1_920 Bool.false Bool.false (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_1011 Bool.false (nat_lit 799) (ec81416_5232_1_1583 D J c i m k (ec81416_5232_1_1147 k) (ec81416_5232_1_1157 k) ec81416_5232_1_848 ec81416_5232_1_844 (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_587 (ec81416_5232_1_1147 k) (ec81416_5232_1_1565 D J c i m k) (ec81416_5232_1_1576 D J c i m k)) (ec81416_5232_1_1585 D J c i m k (ec81416_5232_1_1118 k) ec81416_5232_1_836 (nat_lit 2) (ec81416_5232_1_1623 D J c i m k)) (ec81416_5232_1_1190 k))) (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_907 Bool.false (nat_lit 26212799) (ec81416_5232_1_1583 D J c i m k ec81416_5232_1_51 ec81416_5232_1_455 ec81416_5232_1_765 ec81416_5232_1_645 (ec81416_5232_1_1577 D J c i m k ec81416_5232_1_417 ec81416_5232_1_51 (ec81416_5232_1_1443 D J c i m k) (ec81416_5232_1_1674 D J c i m k)) (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_33 ec81416_5232_1_455 ec81416_5232_1_279 (ec81416_5232_1_1697 D J c i m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

private theorem ec81416_5232_1_1740 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_933 ec81416_5232_1_979) (Bool.or Bool.false Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_933 ec81416_5232_1_979 Bool.false Bool.true (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_925 Bool.false (nat_lit 26214399) (ec81416_5232_1_1548 D J c i m k (ec81416_5232_1_1173 i m) (ec81416_5232_1_1132 k) ec81416_5232_1_779 ec81416_5232_1_699 (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_477 (ec81416_5232_1_1173 i m) (ec81416_5232_1_1472 D J c i m k) (ec81416_5232_1_1636 D J c i m k)) (ec81416_5232_1_1537 D J c i m k ec81416_5232_1_357 (ec81416_5232_1_1132 k) (ec81416_5232_1_1411 D J c m) (ec81416_5232_1_1669 D J c i m k)) (ec81416_5232_1_1524 D J c i genericMarker m k a a_1))) (ec81416_5232_1_1719 D J c i genericMarker m k a)

private theorem ec81416_5232_1_1741 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) ec81416_5232_1_1072 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_1057 ec81416_5232_1_1072) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_1057 ec81416_5232_1_1072 Bool.true Bool.true (ec81416_5232_1_1740 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1742 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_810 ec81416_5232_1_1077) (Bool.or Bool.false Bool.false) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_810 ec81416_5232_1_1077 Bool.false Bool.false (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_797 Bool.false (nat_lit 26212799) (ec81416_5232_1_1582 D J c i m k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1164 J i) (nat_lit 0) ec81416_5232_1_792 (ec81416_5232_1_1589 D J c i m k) (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_456 (ec81416_5232_1_1164 J i) (ec81416_5232_1_1457 D J c i m k) (ec81416_5232_1_1665 D J c i m k)) (ec81416_5232_1_1444 D J c i genericMarker))) (ec81416_5232_1_1736 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1743 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_976 ec81416_5232_1_1019) (Bool.or Bool.false Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_976 ec81416_5232_1_1019 Bool.false Bool.true (ec81416_5232_1_1584 D J c i m k ec81416_5232_1_962 Bool.false (nat_lit 24) (ec81416_5232_1_1582 D J c i m k (ec81416_5232_1_88 c) (ec81416_5232_1_1126 D J c) ec81416_5232_1_837 ec81416_5232_1_708 (ec81416_5232_1_1586 D J c i m k (ec81416_5232_1_52 c) ec81416_5232_1_834 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_5232_1_1578 D J c i m k) (ec81416_5232_1_26 c) ec81416_5232_1_834 (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_527 (ec81416_5232_1_26 c) (ec81416_5232_1_1525 D J c i m k) (ec81416_5232_1_1624 D J c i m k)))) (ec81416_5232_1_1575 D J c i m k ec81416_5232_1_208 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1355 D m k) (ec81416_5232_1_1691 D J c i m k)) (ec81416_5232_1_1130 D J c))) (ec81416_5232_1_1724 D J c i genericMarker m k)

private theorem ec81416_5232_1_1744 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) ec81416_5232_1_1087 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1067 ec81416_5232_1_1087) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_1067 ec81416_5232_1_1087 Bool.true Bool.false (ec81416_5232_1_1743 D J c i genericMarker m k)

private theorem ec81416_5232_1_1745 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add ec81416_5232_1_952 ec81416_5232_1_1062) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1516 D J c i m ec81416_5232_1_952 ec81416_5232_1_1062 Bool.true Bool.true (ec81416_5232_1_1509 D J c i m ec81416_5232_1_944 Bool.true (nat_lit 12025908428799) (ec81416_5232_1_1510 D J c i m (ec81416_5232_1_157 D) (ec81416_5232_1_352 D) ec81416_5232_1_663 ec81416_5232_1_831 (ec81416_5232_1_1513 D J c i m (ec81416_5232_1_109 D) ec81416_5232_1_649 (nat_lit 65536) (ec81416_5232_1_1507 D J c i m ec81416_5232_1_366 (ec81416_5232_1_109 D) (ec81416_5232_1_1385 D m) (ec81416_5232_1_1637 D J c i m))) (ec81416_5232_1_1512 D J c i m (ec81416_5232_1_48 D) ec81416_5232_1_151 ec81416_5232_1_591 ec81416_5232_1_554 (ec81416_5232_1_1503 D J c i m ec81416_5232_1_121 (ec81416_5232_1_48 D) (ec81416_5232_1_1199 m) (ec81416_5232_1_1650 D J c i m)) (ec81416_5232_1_1668 D J c i m)) (ec81416_5232_1_237 D))) (ec81416_5232_1_1728 D J c i genericMarker m a)

private theorem ec81416_5232_1_1746 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) ec81416_5232_1_1094 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add ec81416_5232_1_1086 ec81416_5232_1_1094) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1516 D J c i m ec81416_5232_1_1086 ec81416_5232_1_1094 Bool.true Bool.true (ec81416_5232_1_1745 D J c i genericMarker m a)

private theorem ec81416_5232_1_1747 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add ec81416_5232_1_1053 ec81416_5232_1_1089) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1516 D J c i m ec81416_5232_1_1053 ec81416_5232_1_1089 Bool.true Bool.true (ec81416_5232_1_1516 D J c i m ec81416_5232_1_582 ec81416_5232_1_1030 Bool.true Bool.true (ec81416_5232_1_1509 D J c i m ec81416_5232_1_550 Bool.true (nat_lit 14538431203897514105933135540298711039) (ec81416_5232_1_1510 D J c i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1505 D J c i m)) (ec81416_5232_1_1662 D J c i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec81416_5232_1_1516 D J c i m ec81416_5232_1_835 ec81416_5232_1_936 Bool.true Bool.false (ec81416_5232_1_1509 D J c i m ec81416_5232_1_828 Bool.true (nat_lit 7881299347898367) (ec81416_5232_1_1510 D J c i m ec81416_5232_1_470 ec81416_5232_1_154 ec81416_5232_1_570 ec81416_5232_1_556 (ec81416_5232_1_1513 D J c i m ec81416_5232_1_455 ec81416_5232_1_555 (nat_lit 100) (ec81416_5232_1_1507 D J c i m ec81416_5232_1_36 ec81416_5232_1_455 ec81416_5232_1_322 (ec81416_5232_1_1658 D J c i m))) (ec81416_5232_1_1518 D J c i m (nat_lit 70) (ec81416_5232_1_1662 D J c i m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec81416_5232_1_1509 D J c i m ec81416_5232_1_929 Bool.false (nat_lit 83886079999) (ec81416_5232_1_1515 D J c i m (ec81416_5232_1_1121 m) (ec81416_5232_1_1150 J i) ec81416_5232_1_771 ec81416_5232_1_748 (ec81416_5232_1_1507 D J c i m ec81416_5232_1_498 (ec81416_5232_1_1121 m) (ec81416_5232_1_1494 D J c i m) (ec81416_5232_1_1504 D J c i m)) (ec81416_5232_1_1503 D J c i m ec81416_5232_1_475 (ec81416_5232_1_1150 J i) (ec81416_5232_1_1465 D J c i m) (ec81416_5232_1_1608 D J c i m)) (ec81416_5232_1_1171 J i m a))))) (ec81416_5232_1_1708 D J c i genericMarker m)

private theorem ec81416_5232_1_1748 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) ec81416_5232_1_1108 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add ec81416_5232_1_1101 ec81416_5232_1_1108) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1516 D J c i m ec81416_5232_1_1101 ec81416_5232_1_1108 Bool.true Bool.true (ec81416_5232_1_1747 D J c i genericMarker m a)

private theorem ec81416_5232_1_1749 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_1004 ec81416_5232_1_1047) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_1004 ec81416_5232_1_1047 Bool.true Bool.true (ec81416_5232_1_1547 D J c i m k ec81416_5232_1_919 ec81416_5232_1_635 Bool.true Bool.true (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_900 Bool.true (nat_lit 24) (ec81416_5232_1_1550 D J c i m k (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1124 i) ec81416_5232_1_693 ec81416_5232_1_738 (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_270 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1384 D m) (ec81416_5232_1_1672 D J c i m k)) (ec81416_5232_1_1664 D J c i m k) (ec81416_5232_1_1378 D J c i genericMarker))) (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_601 Bool.true (nat_lit 63382499788265979654129781309039) (ec81416_5232_1_1550 D J c i m k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_597 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1541 D J c i m k)) (ec81416_5232_1_1692 D J c i m k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_5232_1_1714 D J c i m k)

private theorem ec81416_5232_1_1750 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) ec81416_5232_1_1097 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_1083 ec81416_5232_1_1097) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_1083 ec81416_5232_1_1097 Bool.true Bool.true (ec81416_5232_1_1749 D J c i genericMarker m k)

private theorem ec81416_5232_1_1751 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_1002 ec81416_5232_1_1045) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1561 D J c i m k ec81416_5232_1_1002 ec81416_5232_1_1045 Bool.true Bool.true (ec81416_5232_1_1561 D J c i m k ec81416_5232_1_918 ec81416_5232_1_634 Bool.true Bool.true (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_908 Bool.true (nat_lit 24) (ec81416_5232_1_1562 D J c i m k (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1124 i) ec81416_5232_1_691 ec81416_5232_1_737 (ec81416_5232_1_1556 D J c i m k ec81416_5232_1_293 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1406 D m) (ec81416_5232_1_1673 D J c i m k)) (ec81416_5232_1_1667 D J c i m k) (ec81416_5232_1_1378 D J c i genericMarker))) (ec81416_5232_1_1569 D J c i m k ec81416_5232_1_619 Bool.true (nat_lit 47536867285413112149165306019839) (ec81416_5232_1_1562 D J c i m k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1559 D J c i m k)) (ec81416_5232_1_1693 D J c i m k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_5232_1_1720 D J c i m k)

private theorem ec81416_5232_1_1752 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) ec81416_5232_1_1093 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_1082 ec81416_5232_1_1093) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1561 D J c i m k ec81416_5232_1_1082 ec81416_5232_1_1093 Bool.true Bool.true (ec81416_5232_1_1751 D J c i genericMarker m k)

private theorem ec81416_5232_1_1753 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_1039 ec81416_5232_1_1091) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) ↦ ec81416_5232_1_1484 D J c i m ec81416_5232_1_1039 ec81416_5232_1_1091 Bool.true Bool.true (ec81416_5232_1_1484 D J c i m ec81416_5232_1_893 ec81416_5232_1_915 Bool.false Bool.true (ec81416_5232_1_1487 D J c i m ec81416_5232_1_887 Bool.false (nat_lit 1638399) (ec81416_5232_1_1483 D J c i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_5232_1_49 J)) (ec81416_5232_1_1126 D J c) ec81416_5232_1_724 ec81416_5232_1_650 (ec81416_5232_1_1489 D J c i m (ec81416_5232_1_49 J) ec81416_5232_1_697 (nat_lit 1048576) (ec81416_5232_1_1477 D J c i m ec81416_5232_1_463 (ec81416_5232_1_49 J) (ec81416_5232_1_1448 D J c i m) (ec81416_5232_1_1603 D J c i m))) (ec81416_5232_1_1626 D J c i m) (ec81416_5232_1_1135 D J c (ec81416_5232_1_49 J) (ec81416_5232_1_726 D J c (ec81416_5232_1_90 J) (ec81416_5232_1_329 D c) (ec81416_5232_1_1006 D J c))).1)) (ec81416_5232_1_1484 D J c i m ec81416_5232_1_564 ec81416_5232_1_819 Bool.true Bool.true (ec81416_5232_1_1487 D J c i m ec81416_5232_1_539 Bool.true (nat_lit 136110869849631940989406006189959240744959) (ec81416_5232_1_1485 D J c i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_515 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1478 D J c i m)) (ec81416_5232_1_1651 D J c i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec81416_5232_1_1487 D J c i m ec81416_5232_1_806 Bool.true (nat_lit 73794857594186104831) (ec81416_5232_1_1485 D J c i m ec81416_5232_1_470 ec81416_5232_1_154 ec81416_5232_1_543 ec81416_5232_1_521 (ec81416_5232_1_1489 D J c i m ec81416_5232_1_455 ec81416_5232_1_528 (nat_lit 100) (ec81416_5232_1_1477 D J c i m ec81416_5232_1_10 ec81416_5232_1_455 ec81416_5232_1_263 (ec81416_5232_1_1644 D J c i m))) (ec81416_5232_1_1493 D J c i m (nat_lit 70) (ec81416_5232_1_1651 D J c i m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))) (ec81416_5232_1_1737 D J c i genericMarker m)

private theorem ec81416_5232_1_1754 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) ec81416_5232_1_1107 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_1102 ec81416_5232_1_1107) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) ↦ ec81416_5232_1_1484 D J c i m ec81416_5232_1_1102 ec81416_5232_1_1107 Bool.true Bool.true (ec81416_5232_1_1753 D J c i genericMarker m)

private theorem ec81416_5232_1_1755 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_1054 ec81416_5232_1_1081) (Bool.or Bool.false Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_1054 ec81416_5232_1_1081 Bool.false Bool.true (ec81416_5232_1_1547 D J c i m k ec81416_5232_1_917 ec81416_5232_1_951 Bool.false Bool.false (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_904 Bool.false (nat_lit 26214399) (ec81416_5232_1_1543 D J c i m k ec81416_5232_1_51 ec81416_5232_1_455 ec81416_5232_1_757 ec81416_5232_1_667 (ec81416_5232_1_1540 D J c i m k ec81416_5232_1_448 ec81416_5232_1_51 (ec81416_5232_1_1458 D J c i m k) (ec81416_5232_1_1652 D J c i m k)) (ec81416_5232_1_1678 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec81416_5232_1_1545 D J c i m k ec81416_5232_1_940 Bool.false (nat_lit 24) (ec81416_5232_1_1548 D J c i m k (ec81416_5232_1_88 c) (ec81416_5232_1_1126 D J c) ec81416_5232_1_826 ec81416_5232_1_685 (ec81416_5232_1_1546 D J c i m k (ec81416_5232_1_52 c) ec81416_5232_1_817 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_5232_1_1541 D J c i m k) (ec81416_5232_1_26 c) ec81416_5232_1_817 (ec81416_5232_1_1537 D J c i m k ec81416_5232_1_523 (ec81416_5232_1_26 c) (ec81416_5232_1_1528 D J c i m k) (ec81416_5232_1_1600 D J c i m k)))) (ec81416_5232_1_1537 D J c i m k ec81416_5232_1_270 (ec81416_5232_1_1126 D J c) (ec81416_5232_1_1384 D m) (ec81416_5232_1_1672 D J c i m k)) (ec81416_5232_1_1130 D J c)))) (ec81416_5232_1_1735 D J c i genericMarker m k a)

private theorem ec81416_5232_1_1756 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_1034 ec81416_5232_1_1065) (Bool.or Bool.false Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1733 D J c i m k (ec81416_5232_1_1734 D J c i genericMarker m k)

private theorem ec81416_5232_1_1757 :
    ∀ (D J : Nat) (c i m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1078 ec81416_5232_1_1088) (Bool.or Bool.false Bool.false) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1723 D J c i m k (ec81416_5232_1_1739 D J c i m k)

private theorem ec81416_5232_1_1758 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1013 ec81416_5232_1_1052) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1731 D J c i genericMarker m k (ec81416_5232_1_1738 D J c i m k a)

private theorem ec81416_5232_1_1759 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) ec81416_5232_1_1104 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1085 ec81416_5232_1_1104) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_1085 ec81416_5232_1_1104 Bool.true Bool.false (ec81416_5232_1_1758 D J c i genericMarker m k a)

private theorem ec81416_5232_1_1760 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1067 ec81416_5232_1_1087) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1744 D J c i genericMarker m k (ec81416_5232_1_1742 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1761 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) ec81416_5232_1_1105 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1103 ec81416_5232_1_1105) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_1103 ec81416_5232_1_1105 Bool.true Bool.true (ec81416_5232_1_1760 D J c i genericMarker m k a a_1)

private theorem ec81416_5232_1_1762 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_1083 ec81416_5232_1_1097) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1750 D J c i genericMarker m k (ec81416_5232_1_1755 D J c i genericMarker m k a)

private theorem ec81416_5232_1_1763 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) ec81416_5232_1_1112 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add ec81416_5232_1_1109 ec81416_5232_1_1112) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1547 D J c i m k ec81416_5232_1_1109 ec81416_5232_1_1112 Bool.true Bool.true (ec81416_5232_1_1762 D J c i genericMarker m k a)

private theorem ec81416_5232_1_1764 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_1082 ec81416_5232_1_1093) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1752 D J c i genericMarker m k (ec81416_5232_1_1756 D J c i genericMarker m k)

private theorem ec81416_5232_1_1765 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) ec81416_5232_1_1113 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add ec81416_5232_1_1106 ec81416_5232_1_1113) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) ↦ ec81416_5232_1_1561 D J c i m k ec81416_5232_1_1106 ec81416_5232_1_1113 Bool.true Bool.true (ec81416_5232_1_1764 D J c i genericMarker m k)

private theorem ec81416_5232_1_1766 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1085 ec81416_5232_1_1104) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1759 D J c i genericMarker m k a (ec81416_5232_1_1757 D J c i m k)

private theorem ec81416_5232_1_1767 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) ec81416_5232_1_1114 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add ec81416_5232_1_1111 ec81416_5232_1_1114) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1580 D J c i m k ec81416_5232_1_1111 ec81416_5232_1_1114 Bool.true Bool.true (ec81416_5232_1_1766 D J c i genericMarker m k a)

private theorem ec81416_5232_1_1772 :
    ∀ (D : Nat) (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_81 d) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1280 D m

private theorem ec81416_5232_1_1776 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_233 d) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1362 J i

private theorem ec81416_5232_1_1777 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_147 d) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1294 J i

private theorem ec81416_5232_1_1778 :
    ∀ (J : Nat) (i : Real), And (@LE.le Real Real.instLE (ec81416_5232_1_49 J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1124 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_5232_1_49 J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_5232_1_1124 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_49 J) → @LE.le Real Real.instLE (ec81416_5232_1_49 J) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1124 i) → @LE.le Real Real.instLE (ec81416_5232_1_1124 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_49 J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_49 J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i)))))))) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1202 J i

private theorem ec81416_5232_1_1781 :
    ∀ (D : Nat) (m : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LT.lt Real Real.instLT (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LE.le Real Real.instLE (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_48 D) → @LE.le Real Real.instLE (ec81416_5232_1_48 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1166 m) → @LE.le Real Real.instLE (ec81416_5232_1_1166 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_48 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1166 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_48 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1166 m)))))))))))))) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1205 D m

private theorem ec81416_5232_1_1785 :
    ∀ (J : Nat) (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_147 (nat_lit 1)) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1498 J i

private theorem ec81416_5232_1_1786 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) ec81416_5232_1_54 (ec81416_5232_1_1181 J i) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1426 J i

private theorem ec81416_5232_1_1791 :
    ∀ (J : Nat) (i : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) ec81416_5232_1_108 ec81416_5232_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_182) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1327 J i

private theorem ec81416_5232_1_1792 :
    ∀ (J : Nat) (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1301 J i) (Nat.add k l) Bool.true :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1307 J i

private theorem ec81416_5232_1_1795 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) ec81416_5232_1_143 (ec81416_5232_1_1320 J i) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1463 J i

private theorem ec81416_5232_1_1796 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_147 d) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1297 J i

private theorem ec81416_5232_1_1798 :
    ∀ (D : Nat) (m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1281 D m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1281 D m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1281 D m) (Nat.add k l) Bool.true :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1295 D m

private theorem ec81416_5232_1_1799 :
    ∀ (D : Nat) (m : Real), And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_5232_1_1144 m) → @LE.le Real Real.instLE (ec81416_5232_1_1144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast D) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_5232_1_1144 m) D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1188 D m

private theorem ec81416_5232_1_1800 :
    ∀ (J : Nat) (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1301 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1312 J i

private theorem ec81416_5232_1_1801 :
    ∀ (J : Nat) (i : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1364 J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1364 J i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1364 J i) (Nat.add k l) (Bool.or s t) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1369 J i

private theorem ec81416_5232_1_1804 :
    ∀ (D : Nat) (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) ec81416_5232_1_29 ec81416_5232_1_274 :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1412 D m

private theorem ec81416_5232_1_1805 :
    ∀ (D : Nat) (m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_81 d) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1278 D m

private theorem ec81416_5232_1_1808 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) ec81416_5232_1_21 ec81416_5232_1_305 :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1591 J i

private theorem ec81416_5232_1_1809 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) ec81416_5232_1_147 (ec81416_5232_1_1279 J i) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1290 J i

private theorem ec81416_5232_1_1813 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1366 J i

private theorem ec81416_5232_1_1817 :
    ∀ (J : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) ec81416_5232_1_82 (ec81416_5232_1_1218 J i) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1532 J i

private theorem ec81416_5232_1_1819 :
    ∀ (D : Nat) (m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1285 D m

private theorem ec81416_5232_1_1820 :
    ∀ (J : Nat) (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_233 d) :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1368 J i

private theorem ec81416_5232_1_1822 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_215 d) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1390 D m k

private theorem ec81416_5232_1_1823 :
    ∀ (D : Nat) (m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1404 D m k

private theorem ec81416_5232_1_1824 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) ec81416_5232_1_146 (ec81416_5232_1_1298 D m) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1521 D m k

private theorem ec81416_5232_1_1825 :
    ∀ (D : Nat) (m k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)) ec81416_5232_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_215 (nat_lit 1)) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1597 D m k

private theorem ec81416_5232_1_1826 :
    ∀ (D : Nat) (m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1396 D m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1400 D m k

private theorem ec81416_5232_1_1828 :
    ∀ (D : Nat) (m k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) ec81416_5232_1_108 ec81416_5232_1_298 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1396 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_108) (Nat.mul n ec81416_5232_1_298) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1408 D m k

private theorem ec81416_5232_1_1830 :
    ∀ (D : Nat) (m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) ec81416_5232_1_71 (ec81416_5232_1_1257 D m) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1592 D m k

private theorem ec81416_5232_1_1831 :
    ∀ (D : Nat) (m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_215 d) :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1393 D m k

private theorem ec81416_5232_1_1833 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1488 D J c i m

private theorem ec81416_5232_1_1836 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_415 (ec81416_5232_1_1431 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1632 D J c i m

private theorem ec81416_5232_1_1838 :
    ∀ (D J : Nat) (c i m x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1513 D J c i m

private theorem ec81416_5232_1_1839 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) ec81416_5232_1_366 (ec81416_5232_1_1385 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1642 D J c i m

private theorem ec81416_5232_1_1840 :
    ∀ (D J : Nat) (c i m : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add k l) (Bool.or s t) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1484 D J c i m

private theorem ec81416_5232_1_1841 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_495 d) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1477 D J c i m

private theorem ec81416_5232_1_1842 :
    ∀ (D J : Nat) (c i m x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1489 D J c i m

private theorem ec81416_5232_1_1843 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_510 d) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1507 D J c i m

private theorem ec81416_5232_1_1844 :
    ∀ (D J : Nat) (c i m : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.mul (Nat.succ n) k) s :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1487 D J c i m

private theorem ec81416_5232_1_1845 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1512 D J c i m

private theorem ec81416_5232_1_1846 :
    ∀ (D J : Nat) (c i m : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.mul (Nat.succ n) k) s :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1509 D J c i m

private theorem ec81416_5232_1_1847 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58153724815590056542583403203723264000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58153724815590056542583403203723264000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58153724815590056542583403203723264000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_510 d) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1503 D J c i m

private theorem ec81416_5232_1_1848 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add k l) Bool.false :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1483 D J c i m

private theorem ec81416_5232_1_1849 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1505 D J c i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add k l) Bool.true :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1510 D J c i m

private theorem ec81416_5232_1_1850 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) (ec81416_5232_1_1149 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_495 ec81416_5232_1_431) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1621 D J c i m

private theorem ec81416_5232_1_1851 :
    ∀ (D J : Nat) (c i m : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add k l) (Bool.or s t) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1516 D J c i m

private theorem ec81416_5232_1_1852 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_486 (ec81416_5232_1_1469 D J c i m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1598 D J c i m

private theorem ec81416_5232_1_1853 :
    ∀ (D J : Nat) (c i m : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) ec81416_5232_1_455 ec81416_5232_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_5232_1_455) (Nat.mul n ec81416_5232_1_535) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1492 D J c i m

private theorem ec81416_5232_1_1854 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_402 (ec81416_5232_1_1410 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1625 D J c i m

private theorem ec81416_5232_1_1855 :
    ∀ (D J : Nat) (c i m : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 544443479398527765070345993783411435110400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 544443479398527765070345993783411435110400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 544443479398527765070345993783411435110400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_495 d) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1481 D J c i m

private theorem ec81416_5232_1_1856 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_5232_1_108) (Nat.mul (nat_lit 1048576) ec81416_5232_1_515) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1654 D J c i m

private theorem ec81416_5232_1_1857 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add k l) Bool.false :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1486 D J c i m

private theorem ec81416_5232_1_1858 :
    ∀ (D J : Nat) (c i m : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m)) ec81416_5232_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_495 ec81416_5232_1_10) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1647 D J c i m

private theorem ec81416_5232_1_1859 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_315 (ec81416_5232_1_1361 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1635 D J c i m

private theorem ec81416_5232_1_1860 :
    ∀ (D J : Nat) (c i m : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) ec81416_5232_1_201 (ec81416_5232_1_1224 D m) :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1639 D J c i m

private theorem ec81416_5232_1_1861 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → @LT.lt Real Real.instLT ec81416_5232_1_160 (ec81416_5232_1_1149 i) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) ↦ ec81416_5232_1_1634 D J c i genericMarker

private theorem ec81416_5232_1_1862 :
    ∀ (D J : Nat) (c i m x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1478 D J c i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add k l) Bool.true :=
  fun (D J : Nat) (c i m : Real) ↦ ec81416_5232_1_1485 D J c i m

private theorem ec81416_5232_1_1863 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1580 D J c i m k

private theorem ec81416_5232_1_1864 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_573 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1540 D J c i m k

private theorem ec81416_5232_1_1865 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1561 D J c i m k

private theorem ec81416_5232_1_1866 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_617 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1575 D J c i m k

private theorem ec81416_5232_1_1867 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1547 D J c i m k

private theorem ec81416_5232_1_1868 :
    ∀ (D J : Nat) (c i m k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1586 D J c i m k

private theorem ec81416_5232_1_1869 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1563 D J c i m k

private theorem ec81416_5232_1_1870 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_494 (ec81416_5232_1_1508 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1630 D J c i m k

private theorem ec81416_5232_1_1871 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_429 (ec81416_5232_1_1453 D J c m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1666 D J c i m k

private theorem ec81416_5232_1_1872 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253514524902572851596731449289700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253514524902572851596731449289700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253514524902572851596731449289700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_617 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1577 D J c i m k

private theorem ec81416_5232_1_1873 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_572 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1556 D J c i m k

private theorem ec81416_5232_1_1875 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_53 (ec81416_5232_1_1261 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1688 D J c i m k

private theorem ec81416_5232_1_1876 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_390 (ec81416_5232_1_1432 D J c m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1671 D J c i m k

private theorem ec81416_5232_1_1877 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 253529999153063918850168632116900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 253529999153063918850168632116900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 253529999153063918850168632116900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_573 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1537 D J c i m k

private theorem ec81416_5232_1_1878 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_433 (ec81416_5232_1_1449 D J c m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1663 D J c i m k

private theorem ec81416_5232_1_1879 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) ec81416_5232_1_527 (ec81416_5232_1_1525 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1633 D J c i m k

private theorem ec81416_5232_1_1880 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1559 D J c i m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1569 D J c i m k

private theorem ec81416_5232_1_1882 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1544 D J c i m k

private theorem ec81416_5232_1_1884 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) ec81416_5232_1_485 (ec81416_5232_1_1497 D J c i m k) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1638 D J c i m k

private theorem ec81416_5232_1_1885 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1584 D J c i m k

private theorem ec81416_5232_1_1886 :
    ∀ (D J : Nat) (c i m k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 190147469141652448771897602867300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 190147469141652448771897602867300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 190147469141652448771897602867300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_572 d) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1553 D J c i m k

private theorem ec81416_5232_1_1887 :
    ∀ (D J : Nat) (c i m k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1545 D J c i m k

private theorem ec81416_5232_1_1888 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1541 D J c i m k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1541 D J c i m k) (Nat.add k_1 l) Bool.false :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1548 D J c i m k

private theorem ec81416_5232_1_1889 :
    ∀ (D J : Nat) (c i m k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) ec81416_5232_1_127 (ec81416_5232_1_1347 D m) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1682 D J c i m k

private theorem ec81416_5232_1_1890 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1559 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1564 D J c i m k

private theorem ec81416_5232_1_1891 :
    ∀ (D J : Nat) (c i m k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_5232_1_1578 D J c i m k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1578 D J c i m k) (Nat.add k_1 l) Bool.true :=
  fun (D J : Nat) (c i m k : Real) ↦ ec81416_5232_1_1581 D J c i m k

private theorem ec81416_5232_1_1892 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m : Real), @Eq Real m (ec81416_5232_1_325 i J) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) m (ec81416_5232_1_1162 D m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1162 D m))) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) ↦ ec81416_5232_1_1594 D J c i genericMarker m a

private theorem ec81416_5232_1_1893 :
    ∀ (D : Nat) (c m k : Real), Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LT.lt Real Real.instLT (ec81416_5232_1_1775 c k) (ec81416_5232_1_1827 D m k) :=
  fun (D : Nat) (c m k : Real) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec81416_5232_1_1827 D m k) (ec81416_5232_1_1775 c k) h

private theorem ec81416_5232_1_1894 :
    ∀ (D J : Nat) (c i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_492 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (D J : Nat) (c i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1607 D J c i genericMarker m k a a_1

private theorem ec81416_5232_1_1895 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ ec81416_5232_1_1605 D J c hc i genericMarker m k a a_1

private theorem ec81416_5232_1_1896 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1775 c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1827 D m k)) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec81416_5232_1_1775 c k) (ec81416_5232_1_1827 D m k) (ec81416_5232_1_1893 D c m k h) (ec81416_5232_1_1895 D J c hc i genericMarker m k a a_1)

private theorem ec81416_5232_1_1897 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1827 D m k) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1775 c k) (ec81416_5232_1_1827 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1775 c k) (ec81416_5232_1_1895 D J c hc i genericMarker m k a a_1)) (ec81416_5232_1_1893 D c m k h)

private theorem ec81416_5232_1_1898 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_5232_1_1827 D m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec81416_5232_1_1816 D m)) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_104 (ec81416_5232_1_1827 D m k) (ec81416_5232_1_1816 D m) (ec81416_5232_1_1897 D J c hc i genericMarker m k a a_1 h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 253514524902572851596731449289700) ec81416_5232_1_617 (ec81416_5232_1_1573 D J c i m k) (Nat.add ec81416_5232_1_1111 ec81416_5232_1_1114) (ec81416_5232_1_1827 D m k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_5232_1_1816 D m)) ec81416_5232_1_662 (Nat.mul (nat_lit 2) ec81416_5232_1_845) (ec81416_5232_1_1698 D J c i m k) (ec81416_5232_1_1868 D J c i m k (ec81416_5232_1_1816 D m) ec81416_5232_1_845 (nat_lit 2) (ec81416_5232_1_1872 D J c i m k ec81416_5232_1_576 (ec81416_5232_1_1816 D m) (ec81416_5232_1_1534 D J c i m k) (ec81416_5232_1_1602 D J c i m k))) (nat_lit 399) ((by decide +kernel)) Bool.true (ec81416_5232_1_1767 D J c i genericMarker m k a (ec81416_5232_1_1761 D J c i genericMarker m k a a_1 (ec81416_5232_1_1863 D J c i m k ec81416_5232_1_1076 ec81416_5232_1_1092 Bool.true Bool.true (ec81416_5232_1_1863 D J c i m k ec81416_5232_1_1027 ec81416_5232_1_968 Bool.false Bool.true (ec81416_5232_1_1885 D J c i m k ec81416_5232_1_1026 Bool.false (nat_lit 26212799) (ec81416_5232_1_1583 D J c i m k (ec81416_5232_1_1132 k) (ec81416_5232_1_1153 k) ec81416_5232_1_680 ec81416_5232_1_984 (ec81416_5232_1_1872 D J c i m k ec81416_5232_1_141 (ec81416_5232_1_1132 k) (ec81416_5232_1_1283 D m k) (ec81416_5232_1_1694 D J c i m k)) (ec81416_5232_1_1579 D J c i m k (ec81416_5232_1_1118 k) ec81416_5232_1_51 ec81416_5232_1_836 ec81416_5232_1_776 (ec81416_5232_1_1623 D J c i m k) (ec81416_5232_1_1866 D J c i m k ec81416_5232_1_417 ec81416_5232_1_51 (ec81416_5232_1_1443 D J c i m k) (ec81416_5232_1_1674 D J c i m k))) (ec81416_5232_1_1894 D J c i genericMarker m k a a_1))) (ec81416_5232_1_1885 D J c i m k ec81416_5232_1_957 Bool.true (nat_lit 26214399) (ec81416_5232_1_1891 D J c i m k (ec81416_5232_1_1803 c k) (ec81416_5232_1_1829 D m k) ec81416_5232_1_824 ec81416_5232_1_717 (ec81416_5232_1_1872 D J c i m k ec81416_5232_1_511 (ec81416_5232_1_1803 c k) (ec81416_5232_1_1881 D J c i m k) (ec81416_5232_1_1879 D J c i m k)) (ec81416_5232_1_1866 D J c i m k ec81416_5232_1_267 (ec81416_5232_1_1829 D m k) (ec81416_5232_1_1373 D J c m k) (ec81416_5232_1_1687 D J c i m k)) (ec81416_5232_1_1896 D J c hc i genericMarker m k a a_1 h)))) (ec81416_5232_1_1863 D J c i m k ec81416_5232_1_1050 ec81416_5232_1_1059 Bool.false Bool.true (ec81416_5232_1_1885 D J c i m k ec81416_5232_1_1048 Bool.false (nat_lit 26214399) (ec81416_5232_1_1587 D J c i m k (ec81416_5232_1_1168 c k) (ec81416_5232_1_1803 c k) ec81416_5232_1_999 ec81416_5232_1_823 (ec81416_5232_1_1588 D J c i m k (ec81416_5232_1_26 c) (ec81416_5232_1_1118 k) ec81416_5232_1_833 ec81416_5232_1_842 (ec81416_5232_1_1872 D J c i m k ec81416_5232_1_527 (ec81416_5232_1_26 c) (ec81416_5232_1_1525 D J c i m k) (ec81416_5232_1_1624 D J c i m k)) (ec81416_5232_1_1872 D J c i m k ec81416_5232_1_560 (ec81416_5232_1_1118 k) (ec81416_5232_1_1530 D J c i m k) (ec81416_5232_1_1616 D J c i m k))) (ec81416_5232_1_1866 D J c i m k ec81416_5232_1_511 (ec81416_5232_1_1803 c k) (ec81416_5232_1_1881 D J c i m k) (ec81416_5232_1_1879 D J c i m k)) (ec81416_5232_1_1606 D J c hc i genericMarker m k a a_1))) (ec81416_5232_1_1863 D J c i m k ec81416_5232_1_1001 ec81416_5232_1_913 Bool.true Bool.true (ec81416_5232_1_1885 D J c i m k ec81416_5232_1_997 Bool.true (nat_lit 399) (ec81416_5232_1_1732 D J c i m k ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_1827 D m k)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1827 D m k) (ec81416_5232_1_1897 D J c hc i genericMarker m k a a_1 h))))) (ec81416_5232_1_1885 D J c i m k ec81416_5232_1_897 Bool.true (nat_lit 3435762483199) (ec81416_5232_1_1891 D J c i m k ec81416_5232_1_160 (ec81416_5232_1_1149 i) ec81416_5232_1_643 ec81416_5232_1_752 (ec81416_5232_1_1868 D J c i m k ec81416_5232_1_108 ec81416_5232_1_633 (nat_lit 18446744073709551616) (ec81416_5232_1_1872 D J c i m k (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 253514524902572851596731449289700)) (ec81416_5232_1_1699 D J c i m k))) (ec81416_5232_1_1866 D J c i m k ec81416_5232_1_388 (ec81416_5232_1_1149 i) (ec81416_5232_1_1430 D J c i m k) (ec81416_5232_1_1677 D J c i m k)) (ec81416_5232_1_1861 D J c i genericMarker)))))))))

private theorem ec81416_5232_1_1899 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_48 D) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_5232_1_48 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_48 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec81416_5232_1_1797 D m) ec81416_5232_1_108 (ec81416_5232_1_1799 D m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 253529999153063918850168632116900) ec81416_5232_1_573 (ec81416_5232_1_1536 D J c i m k) (Nat.add ec81416_5232_1_1109 ec81416_5232_1_1112) ec81416_5232_1_108 (ec81416_5232_1_1797 D m) ec81416_5232_1_597 (ec81416_5232_1_583 ec81416_5232_1_42) (ec81416_5232_1_1692 D J c i m k) (ec81416_5232_1_1864 D J c i m k ec81416_5232_1_42 (ec81416_5232_1_1797 D m) ec81416_5232_1_313 (ec81416_5232_1_1685 D J c i m k)) (nat_lit 399) ((by decide +kernel)) (ec81416_5232_1_1763 D J c i genericMarker m k a (ec81416_5232_1_1867 D J c i m k ec81416_5232_1_1096 ec81416_5232_1_1100 Bool.true Bool.true (ec81416_5232_1_1741 D J c i genericMarker m k a a_1 (ec81416_5232_1_1867 D J c i m k ec81416_5232_1_1024 ec81416_5232_1_950 Bool.false Bool.true (ec81416_5232_1_1887 D J c i m k ec81416_5232_1_1022 Bool.false (nat_lit 26214399) (ec81416_5232_1_1543 D J c i m k (ec81416_5232_1_1132 k) (ec81416_5232_1_1153 k) ec81416_5232_1_701 ec81416_5232_1_970 (ec81416_5232_1_1864 D J c i m k ec81416_5232_1_357 (ec81416_5232_1_1132 k) (ec81416_5232_1_1411 D J c m) (ec81416_5232_1_1669 D J c i m k)) (ec81416_5232_1_1882 D J c i m k (ec81416_5232_1_1118 k) ec81416_5232_1_51 ec81416_5232_1_829 ec81416_5232_1_762 (ec81416_5232_1_1877 D J c i m k ec81416_5232_1_551 (ec81416_5232_1_1118 k) (ec81416_5232_1_1533 D J c i m k) (ec81416_5232_1_1539 D J c i m k)) (ec81416_5232_1_1877 D J c i m k ec81416_5232_1_448 ec81416_5232_1_51 (ec81416_5232_1_1458 D J c i m k) (ec81416_5232_1_1652 D J c i m k))) (ec81416_5232_1_1894 D J c i genericMarker m k a a_1))) (ec81416_5232_1_1887 D J c i m k ec81416_5232_1_943 Bool.true (nat_lit 26214399) (ec81416_5232_1_1550 D J c i m k (ec81416_5232_1_1803 c k) (ec81416_5232_1_1829 D m k) ec81416_5232_1_805 ec81416_5232_1_715 (ec81416_5232_1_1864 D J c i m k ec81416_5232_1_509 (ec81416_5232_1_1803 c k) (ec81416_5232_1_1520 D J c i m k) (ec81416_5232_1_1612 D J c i m k)) (ec81416_5232_1_1877 D J c i m k ec81416_5232_1_391 (ec81416_5232_1_1829 D m k) (ec81416_5232_1_1837 D J c m k) (ec81416_5232_1_1878 D J c i m k)) (ec81416_5232_1_1896 D J c hc i genericMarker m k a a_1 h))))) (ec81416_5232_1_1704 D J c hc i genericMarker m k a a_1 (ec81416_5232_1_1867 D J c i m k ec81416_5232_1_1005 ec81416_5232_1_998 Bool.false Bool.false (ec81416_5232_1_1887 D J c i m k ec81416_5232_1_1003 Bool.false (nat_lit 26214399) (ec81416_5232_1_1888 D J c i m k (ec81416_5232_1_1789 D m) (ec81416_5232_1_1780 D m) ec81416_5232_1_622 ec81416_5232_1_921 (ec81416_5232_1_1864 D J c i m k ec81416_5232_1_72 (ec81416_5232_1_1789 D m) (ec81416_5232_1_1773 D m) (ec81416_5232_1_1889 D J c i m k)) (ec81416_5232_1_1882 D J c i m k (ec81416_5232_1_1121 m) (ec81416_5232_1_1788 D m) ec81416_5232_1_790 ec81416_5232_1_637 (ec81416_5232_1_1877 D J c i m k ec81416_5232_1_481 (ec81416_5232_1_1121 m) (ec81416_5232_1_1495 D J c i m k) (ec81416_5232_1_1629 D J c i m k)) (ec81416_5232_1_1877 D J c i m k ec81416_5232_1_127 (ec81416_5232_1_1788 D m) (ec81416_5232_1_1347 D m) (ec81416_5232_1_1679 D J c i m k))) (ec81416_5232_1_1892 D J c i genericMarker m a))) (ec81416_5232_1_1887 D J c i m k ec81416_5232_1_995 Bool.false (nat_lit 26214399) (ec81416_5232_1_1888 D J c i m k (ec81416_5232_1_1829 D m k) (ec81416_5232_1_1814 D m) ec81416_5232_1_716 ec81416_5232_1_877 (ec81416_5232_1_1864 D J c i m k ec81416_5232_1_391 (ec81416_5232_1_1829 D m k) (ec81416_5232_1_1837 D J c m k) (ec81416_5232_1_1878 D J c i m k)) (ec81416_5232_1_1882 D J c i m k (ec81416_5232_1_1789 D m) ec81416_5232_1_467 ec81416_5232_1_632 ec81416_5232_1_689 (ec81416_5232_1_1877 D J c i m k ec81416_5232_1_72 (ec81416_5232_1_1789 D m) (ec81416_5232_1_1773 D m) (ec81416_5232_1_1889 D J c i m k)) (ec81416_5232_1_1552 D J c i m k ec81416_5232_1_455 ec81416_5232_1_667 (nat_lit 1) (ec81416_5232_1_1678 D J c i m k))) (ec81416_5232_1_1898 D J c hc i genericMarker m k a a_1 h)))))))))

private theorem ec81416_5232_1_1900 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_5232_1_1124 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec81416_5232_1_1806 D m)) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_104 (ec81416_5232_1_1124 i) (ec81416_5232_1_1806 D m) (ec81416_5232_1_1414 D J c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 190147469141652448771897602867300) ec81416_5232_1_572 (ec81416_5232_1_1538 D J c i m k) (Nat.add ec81416_5232_1_1106 ec81416_5232_1_1113) (ec81416_5232_1_1124 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_5232_1_1806 D m)) ec81416_5232_1_737 (Nat.mul (nat_lit 2) ec81416_5232_1_660) (ec81416_5232_1_1667 D J c i m k) (ec81416_5232_1_1568 D J c i m k (ec81416_5232_1_1806 D m) ec81416_5232_1_660 (nat_lit 2) (ec81416_5232_1_1873 D J c i m k ec81416_5232_1_192 (ec81416_5232_1_1806 D m) (ec81416_5232_1_1370 D m) (ec81416_5232_1_1676 D J c i m k))) (nat_lit 13107199) ((by decide +kernel)) Bool.true (ec81416_5232_1_1765 D J c i genericMarker m k (ec81416_5232_1_1865 D J c i m k ec81416_5232_1_1099 ec81416_5232_1_1098 Bool.true Bool.true (ec81416_5232_1_1865 D J c i m k ec81416_5232_1_1073 ec81416_5232_1_1071 Bool.false Bool.true (ec81416_5232_1_1865 D J c i m k ec81416_5232_1_1032 ec81416_5232_1_932 Bool.false Bool.false (ec81416_5232_1_1880 D J c i m k ec81416_5232_1_1029 Bool.false (nat_lit 26214399) (ec81416_5232_1_1566 D J c i m k (ec81416_5232_1_1192 i m) (ec81416_5232_1_1787 i m) ec81416_5232_1_971 ec81416_5232_1_781 (ec81416_5232_1_1567 D J c i m k (ec81416_5232_1_1121 m) (ec81416_5232_1_1151 i) ec81416_5232_1_789 ec81416_5232_1_796 (ec81416_5232_1_1873 D J c i m k ec81416_5232_1_485 (ec81416_5232_1_1121 m) (ec81416_5232_1_1883 D J c i m k) (ec81416_5232_1_1870 D J c i m k)) (ec81416_5232_1_1873 D J c i m k ec81416_5232_1_494 (ec81416_5232_1_1151 i) (ec81416_5232_1_1508 D J c i m k) (ec81416_5232_1_1622 D J c i m k))) (ec81416_5232_1_1886 D J c i m k ec81416_5232_1_474 (ec81416_5232_1_1787 i m) (ec81416_5232_1_1874 D J c i m k) (ec81416_5232_1_1884 D J c i m k)) (ec81416_5232_1_1527 D J c i genericMarker m a))) (ec81416_5232_1_1880 D J c i m k ec81416_5232_1_924 Bool.false (nat_lit 26214399) (ec81416_5232_1_1869 D J c i m k (ec81416_5232_1_1787 i m) (ec81416_5232_1_1132 k) ec81416_5232_1_786 ec81416_5232_1_700 (ec81416_5232_1_1873 D J c i m k ec81416_5232_1_474 (ec81416_5232_1_1787 i m) (ec81416_5232_1_1874 D J c i m k) (ec81416_5232_1_1884 D J c i m k)) (ec81416_5232_1_1886 D J c i m k ec81416_5232_1_370 (ec81416_5232_1_1132 k) (ec81416_5232_1_1832 D J c m) (ec81416_5232_1_1876 D J c i m k)) (ec81416_5232_1_1524 D J c i genericMarker m k a a_1)))) (ec81416_5232_1_1865 D J c i m k ec81416_5232_1_1025 ec81416_5232_1_949 Bool.false Bool.true (ec81416_5232_1_1880 D J c i m k ec81416_5232_1_1021 Bool.false (nat_lit 26214399) (ec81416_5232_1_1570 D J c i m k (ec81416_5232_1_1132 k) (ec81416_5232_1_1153 k) ec81416_5232_1_703 ec81416_5232_1_969 (ec81416_5232_1_1873 D J c i m k ec81416_5232_1_370 (ec81416_5232_1_1132 k) (ec81416_5232_1_1832 D J c m) (ec81416_5232_1_1876 D J c i m k)) (ec81416_5232_1_1890 D J c i m k (ec81416_5232_1_1118 k) ec81416_5232_1_51 ec81416_5232_1_827 ec81416_5232_1_756 (ec81416_5232_1_1886 D J c i m k ec81416_5232_1_558 (ec81416_5232_1_1118 k) (ec81416_5232_1_1535 D J c i m k) (ec81416_5232_1_1557 D J c i m k)) (ec81416_5232_1_1886 D J c i m k ec81416_5232_1_452 ec81416_5232_1_51 (ec81416_5232_1_1464 D J c i m k) (ec81416_5232_1_1653 D J c i m k))) (ec81416_5232_1_1894 D J c i genericMarker m k a a_1))) (ec81416_5232_1_1880 D J c i m k ec81416_5232_1_939 Bool.true (nat_lit 26214399) (ec81416_5232_1_1562 D J c i m k (ec81416_5232_1_1803 c k) (ec81416_5232_1_1829 D m k) ec81416_5232_1_807 ec81416_5232_1_720 (ec81416_5232_1_1873 D J c i m k ec81416_5232_1_516 (ec81416_5232_1_1803 c k) (ec81416_5232_1_1523 D J c i m k) (ec81416_5232_1_1613 D J c i m k)) (ec81416_5232_1_1886 D J c i m k ec81416_5232_1_390 (ec81416_5232_1_1829 D m k) (ec81416_5232_1_1834 D J c m k) (ec81416_5232_1_1871 D J c i m k)) (ec81416_5232_1_1896 D J c hc i genericMarker m k a a_1 h))))) (ec81416_5232_1_1709 D J c hc i genericMarker m k a a_1 (ec81416_5232_1_1865 D J c i m k ec81416_5232_1_1000 ec81416_5232_1_994 Bool.false Bool.false (ec81416_5232_1_1880 D J c i m k ec81416_5232_1_996 Bool.false (nat_lit 26214399) (ec81416_5232_1_1869 D J c i m k (ec81416_5232_1_1789 D m) (ec81416_5232_1_1780 D m) ec81416_5232_1_614 ec81416_5232_1_916 (ec81416_5232_1_1873 D J c i m k ec81416_5232_1_27 (ec81416_5232_1_1789 D m) ec81416_5232_1_259 (ec81416_5232_1_1875 D J c i m k)) (ec81416_5232_1_1890 D J c i m k (ec81416_5232_1_1121 m) (ec81416_5232_1_1788 D m) ec81416_5232_1_788 ec81416_5232_1_626 (ec81416_5232_1_1886 D J c i m k ec81416_5232_1_485 (ec81416_5232_1_1121 m) (ec81416_5232_1_1883 D J c i m k) (ec81416_5232_1_1870 D J c i m k)) (ec81416_5232_1_1886 D J c i m k ec81416_5232_1_53 (ec81416_5232_1_1788 D m) (ec81416_5232_1_1261 D m) (ec81416_5232_1_1683 D J c i m k))) (ec81416_5232_1_1892 D J c i genericMarker m a))) (ec81416_5232_1_1880 D J c i m k ec81416_5232_1_987 Bool.false (nat_lit 26214399) (ec81416_5232_1_1869 D J c i m k (ec81416_5232_1_1829 D m k) (ec81416_5232_1_1814 D m) ec81416_5232_1_718 ec81416_5232_1_864 (ec81416_5232_1_1873 D J c i m k ec81416_5232_1_390 (ec81416_5232_1_1829 D m k) (ec81416_5232_1_1834 D J c m k) (ec81416_5232_1_1871 D J c i m k)) (ec81416_5232_1_1890 D J c i m k (ec81416_5232_1_1789 D m) ec81416_5232_1_467 ec81416_5232_1_613 ec81416_5232_1_671 (ec81416_5232_1_1886 D J c i m k ec81416_5232_1_27 (ec81416_5232_1_1789 D m) ec81416_5232_1_259 (ec81416_5232_1_1875 D J c i m k)) (ec81416_5232_1_1560 D J c i m k ec81416_5232_1_455 ec81416_5232_1_646 (nat_lit 1) (ec81416_5232_1_1684 D J c i m k))) (ec81416_5232_1_1898 D J c hc i genericMarker m k a a_1 h))))))))

private theorem ec81416_5232_1_1901 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1154 m) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_5232_1_1154 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_1154 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec81416_5232_1_1797 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_1154 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_48 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec81416_5232_1_1797 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ((ec81416_5232_1_1799 D m).2 (ec81416_5232_1_1609 D J c i genericMarker m a)) (ec81416_5232_1_1899 D J c hc i genericMarker m k a a_1 h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_5232_1_1797 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_1797 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec81416_5232_1_1816 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec81416_5232_1_1213 D m).2.1 (ec81416_5232_1_1434 D J c i genericMarker m a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_5232_1_1816 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_1816 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec81416_5232_1_1789 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_1816 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1816 D m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec81416_5232_1_1789 D m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_1816 D m)).1 (ec81416_5232_1_1614 D J c i genericMarker m a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8892) ec81416_5232_1_81 (ec81416_5232_1_1260 D m) (Nat.add ec81416_5232_1_462 ec81416_5232_1_326) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1789 D m) (nat_lit 0) (ec81416_5232_1_97 ec81416_5232_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_5232_1_1771 D m)) (ec81416_5232_1_1805 D m ec81416_5232_1_29 (ec81416_5232_1_1789 D m) ec81416_5232_1_274 (ec81416_5232_1_1819 D m)) (nat_lit 49) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1771 D m) ec81416_5232_1_462 ec81416_5232_1_326 Bool.true Bool.true (ec81416_5232_1_1798 D m ec81416_5232_1_172 (ec81416_5232_1_1768 D m) ec81416_5232_1_184 ec81416_5232_1_321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1771 D m) ec81416_5232_1_108 ec81416_5232_1_139 (nat_lit 2173) (ec81416_5232_1_1805 D m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8892)) (ec81416_5232_1_1804 D m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1771 D m) (ec81416_5232_1_1789 D m) ec81416_5232_1_193 (nat_lit 50) (ec81416_5232_1_1772 D m ec81416_5232_1_29 (ec81416_5232_1_1789 D m) ec81416_5232_1_274 (ec81416_5232_1_1819 D m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 47160) ec81416_5232_1_215 (ec81416_5232_1_1376 D m k) (Nat.add ec81416_5232_1_565 ec81416_5232_1_873) ec81416_5232_1_172 (ec81416_5232_1_1768 D m) (Nat.mul (nat_lit 2173) ec81416_5232_1_298) (Nat.mul (nat_lit 50) ec81416_5232_1_347) (ec81416_5232_1_1828 D m k (nat_lit 2173) (ec81416_5232_1_1825 D m k)) (ec81416_5232_1_1823 D m k (ec81416_5232_1_1789 D m) ec81416_5232_1_347 (nat_lit 50) (ec81416_5232_1_1831 D m k ec81416_5232_1_17 (ec81416_5232_1_1789 D m) ec81416_5232_1_262 (ec81416_5232_1_1830 D m k))) (nat_lit 4) ((by decide +kernel)) (ec81416_5232_1_1398 D m k ec81416_5232_1_565 ec81416_5232_1_873 Bool.true Bool.true (ec81416_5232_1_1826 D m k ec81416_5232_1_537 Bool.true (nat_lit 24) (ec81416_5232_1_1402 D m k ec81416_5232_1_465 ec81416_5232_1_176 ec81416_5232_1_423 ec81416_5232_1_343 (ec81416_5232_1_1823 D m k ec81416_5232_1_455 ec81416_5232_1_392 (nat_lit 10) (ec81416_5232_1_1831 D m k ec81416_5232_1_71 ec81416_5232_1_455 (ec81416_5232_1_1812 D m) (ec81416_5232_1_1824 D m k))) (ec81416_5232_1_1828 D m k (nat_lit 7) (ec81416_5232_1_1825 D m k)) ec81416_5232_1_1110)) (ec81416_5232_1_1727 D J c i genericMarker m k a a_1 (ec81416_5232_1_1826 D m k ec81416_5232_1_696 Bool.false (nat_lit 249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1821 D m k) (ec81416_5232_1_1829 D m k) (ec81416_5232_1_1814 D m) ec81416_5232_1_432 ec81416_5232_1_524 (ec81416_5232_1_1831 D m k ec81416_5232_1_146 (ec81416_5232_1_1829 D m k) (ec81416_5232_1_1298 D m) (ec81416_5232_1_1391 D m k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1821 D m k) (ec81416_5232_1_1789 D m) ec81416_5232_1_467 ec81416_5232_1_351 ec81416_5232_1_418 (ec81416_5232_1_1822 D m k ec81416_5232_1_17 (ec81416_5232_1_1789 D m) ec81416_5232_1_262 (ec81416_5232_1_1830 D m k)) (ec81416_5232_1_1403 D m k ec81416_5232_1_455 ec81416_5232_1_394 (nat_lit 1) (ec81416_5232_1_1822 D m k ec81416_5232_1_71 ec81416_5232_1_455 (ec81416_5232_1_1812 D m) (ec81416_5232_1_1824 D m k)))) (ec81416_5232_1_1898 D J c hc i genericMarker m k a a_1 h))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1771 D m) ec81416_5232_1_224 Bool.true (nat_lit 2172) (ec81416_5232_1_1798 D m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1771 D m)) (ec81416_5232_1_1772 D m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8892)) (ec81416_5232_1_1804 D m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))

private theorem ec81416_5232_1_1902 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1784 J i) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1810 J i) (ec81416_5232_1_1784 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1121 m) (ec81416_5232_1_1810 J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec81416_5232_1_61 (ec81416_5232_1_1275 m) (Nat.add ec81416_5232_1_195 ec81416_5232_1_446) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1121 m) (nat_lit 0) ec81416_5232_1_225 (ec81416_5232_1_1324 m) (ec81416_5232_1_1422 m) (nat_lit 99) ((by decide +kernel)) (ec81416_5232_1_1322 m ec81416_5232_1_195 ec81416_5232_1_446 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1313 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1154 m) (nat_lit 0) ec81416_5232_1_125 (ec81416_5232_1_1318 m) (ec81416_5232_1_1462 m) (ec81416_5232_1_1901 D J c hc i genericMarker m k a a_1 h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_5232_1_1313 m) (ec81416_5232_1_1154 m) (ec81416_5232_1_1160 m) ec81416_5232_1_132 ec81416_5232_1_282 (ec81416_5232_1_1459 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1313 m) (ec81416_5232_1_1121 m) ec81416_5232_1_194 (nat_lit 100) (ec81416_5232_1_1424 m)) (ec81416_5232_1_1189 m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec81416_5232_1_1121 m) (ec81416_5232_1_1810 J i) (ec81416_5232_1_1171 J i m a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec81416_5232_1_1810 J i) (ec81416_5232_1_1784 J i) (ec81416_5232_1_1161 J i))

private theorem ec81416_5232_1_1903 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_49 J) (ec81416_5232_1_1124 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_49 J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1124 i))) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ (ec81416_5232_1_1778 J i).2.2.2.2.1 (ec81416_5232_1_1902 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1904 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1176 m) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 264) ec81416_5232_1_113 (ec81416_5232_1_1209 m) (Nat.add ec81416_5232_1_314 ec81416_5232_1_749) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1176 m) (nat_lit 0) (ec81416_5232_1_158 ec81416_5232_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_5232_1_1255 m)) (ec81416_5232_1_1253 m ec81416_5232_1_74 (ec81416_5232_1_1176 m) ec81416_5232_1_605 (ec81416_5232_1_1249 m)) (nat_lit 0) ((by decide +kernel)) (ec81416_5232_1_1266 m ec81416_5232_1_314 ec81416_5232_1_749 Bool.false Bool.true (ec81416_5232_1_1276 m ec81416_5232_1_163 (nat_lit 0) ec81416_5232_1_207 (ec81416_5232_1_1264 m) (ec81416_5232_1_1243 m (nat_lit 1) ec81416_5232_1_163 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_5232_1_1428 m)) ec81416_5232_1_331) (ec81416_5232_1_1266 m ec81416_5232_1_409 ec81416_5232_1_595 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1255 m) ec81416_5232_1_342 Bool.false (nat_lit 63) (ec81416_5232_1_1276 m ec81416_5232_1_455 (nat_lit 0) ec81416_5232_1_319 (ec81416_5232_1_1264 m) (ec81416_5232_1_1243 m ec81416_5232_1_41 ec81416_5232_1_455 ec81416_5232_1_376 (ec81416_5232_1_1383 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec81416_5232_1_77 ec81416_5232_1_600 (Nat.add ec81416_5232_1_332 ec81416_5232_1_457) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_455 (nat_lit 0) (ec81416_5232_1_92 ec81416_5232_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec81416_5232_1_653) (ec81416_5232_1_657 ec81416_5232_1_28 ec81416_5232_1_455 ec81416_5232_1_285 ec81416_5232_1_655) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_5232_1_653 ec81416_5232_1_332 ec81416_5232_1_457 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_5232_1_653 ec81416_5232_1_229 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec81416_5232_1_653 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec81416_5232_1_653) (ec81416_5232_1_656 (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec81416_5232_1_963) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_5232_1_653 ec81416_5232_1_178 ec81416_5232_1_470 ec81416_5232_1_206 ec81416_5232_1_277 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_5232_1_653 ec81416_5232_1_108 ec81416_5232_1_123 (nat_lit 69) (ec81416_5232_1_657 (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec81416_5232_1_963)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_5232_1_653 ec81416_5232_1_455 ec81416_5232_1_190 (nat_lit 100) (ec81416_5232_1_656 ec81416_5232_1_28 ec81416_5232_1_455 ec81416_5232_1_285 ec81416_5232_1_655)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1255 m) ec81416_5232_1_540 (ec81416_5232_1_1176 m) ec81416_5232_1_472 ec81416_5232_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_5232_1_1255 m) ec81416_5232_1_163 ec81416_5232_1_476 ec81416_5232_1_226 ec81416_5232_1_346 (ec81416_5232_1_1253 m (nat_lit 1) ec81416_5232_1_163 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_5232_1_1428 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1255 m) ec81416_5232_1_455 ec81416_5232_1_271 (nat_lit 64) (ec81416_5232_1_1253 m ec81416_5232_1_41 ec81416_5232_1_455 ec81416_5232_1_376 (ec81416_5232_1_1383 m)))) (ec81416_5232_1_1243 m ec81416_5232_1_74 (ec81416_5232_1_1176 m) ec81416_5232_1_605 (ec81416_5232_1_1249 m)) (ec81416_5232_1_324 (ec81416_5232_1_1154 m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 483570327845851669463040004) ec81416_5232_1_70 (ec81416_5232_1_1194 m) (Nat.add ec81416_5232_1_442 ec81416_5232_1_330) ec81416_5232_1_160 (ec81416_5232_1_1154 m) (Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_112) (ec81416_5232_1_87 ec81416_5232_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1227 m) ec81416_5232_1_108 ec81416_5232_1_112 (nat_lit 18446744073709551616) (ec81416_5232_1_1413 m)) (ec81416_5232_1_1222 m ec81416_5232_1_1 (ec81416_5232_1_1154 m) ec81416_5232_1_272 (ec81416_5232_1_1229 m)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1227 m) ec81416_5232_1_442 ec81416_5232_1_330 Bool.true Bool.true (ec81416_5232_1_1232 m ec81416_5232_1_170 (ec81416_5232_1_1154 m) ec81416_5232_1_203 ec81416_5232_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1227 m) ec81416_5232_1_108 ec81416_5232_1_116 (nat_lit 120892581961462917365760000) (ec81416_5232_1_1222 m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669463040004)) (ec81416_5232_1_1371 m))) (ec81416_5232_1_1220 m ec81416_5232_1_1 (ec81416_5232_1_1154 m) ec81416_5232_1_272 (ec81416_5232_1_1229 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 483570327845851669463040404) ec81416_5232_1_115 (ec81416_5232_1_1272 m) (Nat.add ec81416_5232_1_507 ec81416_5232_1_499) ec81416_5232_1_170 (ec81416_5232_1_1154 m) (Nat.mul (nat_lit 120892581961462917365760000) ec81416_5232_1_202) (ec81416_5232_1_152 ec81416_5232_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1302 m) ec81416_5232_1_108 ec81416_5232_1_202 (nat_lit 120892581961462917365760000) (ec81416_5232_1_1288 m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669463040404)) (ec81416_5232_1_1455 m))) (ec81416_5232_1_1289 m ec81416_5232_1_35 (ec81416_5232_1_1154 m) ec81416_5232_1_255 (ec81416_5232_1_1417 m)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1302 m) ec81416_5232_1_507 ec81416_5232_1_499 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1302 m) ec81416_5232_1_484 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1302 m) ec81416_5232_1_179 (ec81416_5232_1_1121 m) ec81416_5232_1_273 ec81416_5232_1_379 (ec81416_5232_1_1314 m ec81416_5232_1_108 ec81416_5232_1_230 (nat_lit 1208925819614629173657600) (ec81416_5232_1_1289 m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669463040404)) (ec81416_5232_1_1455 m))) (ec81416_5232_1_1288 m ec81416_5232_1_56 (ec81416_5232_1_1121 m) (ec81416_5232_1_1195 m) (ec81416_5232_1_1303 m)) (ec81416_5232_1_219 (ec81416_5232_1_1810 J i) (ec81416_5232_1_1121 m) (ec81416_5232_1_219 (ec81416_5232_1_1784 J i) (ec81416_5232_1_1810 J i) (ec81416_5232_1_204 (ec81416_5232_1_1279 J i) ec81416_5232_1_820 ec81416_5232_1_179 (ec81416_5232_1_1784 J i) ec81416_5232_1_308 ec81416_5232_1_284 (ec81416_5232_1_1791 J i (nat_lit 1208925819614629173657600) (ec81416_5232_1_1785 J i)) (ec81416_5232_1_1777 J i ec81416_5232_1_3 (ec81416_5232_1_1784 J i) ec81416_5232_1_310 (ec81416_5232_1_1786 J i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_5232_1_1783 J i) ec81416_5232_1_502 ec81416_5232_1_602 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1783 J i) ec81416_5232_1_490 Bool.true (nat_lit 65535) (ec81416_5232_1_1792 J i ec81416_5232_1_160 (ec81416_5232_1_1782 J i) ec81416_5232_1_299 ec81416_5232_1_364 (ec81416_5232_1_1800 J i ec81416_5232_1_108 ec81416_5232_1_236 (nat_lit 18446744073709551616) (ec81416_5232_1_1777 J i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec81416_5232_1_1461 J i))) (ec81416_5232_1_1796 J i ec81416_5232_1_54 (ec81416_5232_1_1782 J i) (ec81416_5232_1_1818 J i) (ec81416_5232_1_1809 J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 73786976294838206476) ec81416_5232_1_233 (ec81416_5232_1_1358 J i) (Nat.add ec81416_5232_1_439 ec81416_5232_1_850) ec81416_5232_1_160 (ec81416_5232_1_1782 J i) (Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_318) (ec81416_5232_1_241 ec81416_5232_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_5232_1_1811 J i) ec81416_5232_1_108 ec81416_5232_1_318 (nat_lit 18446744073709551616) (ec81416_5232_1_1776 J i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206476)) (ec81416_5232_1_1808 J i))) (ec81416_5232_1_1820 J i ec81416_5232_1_21 (ec81416_5232_1_1782 J i) ec81416_5232_1_305 (ec81416_5232_1_1817 J i)) (nat_lit 0) ((by decide +kernel)) (ec81416_5232_1_1801 J i ec81416_5232_1_439 ec81416_5232_1_850 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_5232_1_1811 J i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_99 J) (nat_lit 0) ec81416_5232_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1811 J i)) (ec81416_5232_1_1776 J i ec81416_5232_1_143 (ec81416_5232_1_99 J) (ec81416_5232_1_1790 J i) (ec81416_5232_1_1813 J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_163 (ec81416_5232_1_99 J) ec81416_5232_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec81416_5232_1_108 (ec81416_5232_1_49 J) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules J).2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_5232_1_49 J) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_49 J) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec81416_5232_1_1784 J i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_49 J) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1124 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_5232_1_1784 J i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec81416_5232_1_1778 J i).1 (ec81416_5232_1_1421 D J c i genericMarker)) (ec81416_5232_1_1902 D J c hc i genericMarker m k a a_1 h)))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_5232_1_1801 J i ec81416_5232_1_512 ec81416_5232_1_692 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_5232_1_1811 J i) ec81416_5232_1_160 (ec81416_5232_1_1149 i) ec81416_5232_1_368 ec81416_5232_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_5232_1_1811 J i) ec81416_5232_1_108 ec81416_5232_1_257 (nat_lit 18446744073709551616) (ec81416_5232_1_1820 J i (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206476)) (ec81416_5232_1_1808 J i))) (ec81416_5232_1_1776 J i ec81416_5232_1_82 (ec81416_5232_1_1149 i) (ec81416_5232_1_1793 J i) (ec81416_5232_1_1795 J i)) (ec81416_5232_1_1861 D J c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1811 J i) (ec81416_5232_1_1794 J i) (ec81416_5232_1_1782 J i) ec81416_5232_1_553 ec81416_5232_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_5232_1_1811 J i) (ec81416_5232_1_99 J) (ec81416_5232_1_1149 i) ec81416_5232_1_421 ec81416_5232_1_395 (ec81416_5232_1_1820 J i ec81416_5232_1_143 (ec81416_5232_1_99 J) (ec81416_5232_1_1790 J i) (ec81416_5232_1_1813 J i)) (ec81416_5232_1_1820 J i ec81416_5232_1_82 (ec81416_5232_1_1149 i) (ec81416_5232_1_1793 J i) (ec81416_5232_1_1795 J i))) (ec81416_5232_1_1776 J i ec81416_5232_1_21 (ec81416_5232_1_1782 J i) ec81416_5232_1_305 (ec81416_5232_1_1817 J i)) (ec81416_5232_1_1903 D J c hc i genericMarker m k a a_1 h))))))) (ec81416_5232_1_1792 J i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_1782 J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1784 J i) ec81416_5232_1_151) ec81416_5232_1_385 ec81416_5232_1_471 (ec81416_5232_1_1800 J i (ec81416_5232_1_1782 J i) ec81416_5232_1_360 (nat_lit 65536) (ec81416_5232_1_1777 J i ec81416_5232_1_54 (ec81416_5232_1_1782 J i) (ec81416_5232_1_1818 J i) (ec81416_5232_1_1809 J i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_5232_1_1783 J i) (ec81416_5232_1_1784 J i) ec81416_5232_1_151 ec81416_5232_1_307 ec81416_5232_1_265 (ec81416_5232_1_1796 J i ec81416_5232_1_3 (ec81416_5232_1_1784 J i) ec81416_5232_1_310 (ec81416_5232_1_1786 J i)) (ec81416_5232_1_1791 J i (nat_lit 1048576) (ec81416_5232_1_1785 J i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_1784 J i)).2.1 (ec81416_5232_1_1444 D J c i genericMarker))))) (ec81416_5232_1_1287 J i)) (ec81416_5232_1_1277 J i m a)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_5232_1_1302 m) (ec81416_5232_1_1160 m) (ec81416_5232_1_1154 m) ec81416_5232_1_406 ec81416_5232_1_323 (ec81416_5232_1_1314 m (ec81416_5232_1_1121 m) ec81416_5232_1_336 (nat_lit 100) (ec81416_5232_1_1289 m ec81416_5232_1_56 (ec81416_5232_1_1121 m) (ec81416_5232_1_1195 m) (ec81416_5232_1_1303 m))) (ec81416_5232_1_1288 m ec81416_5232_1_35 (ec81416_5232_1_1154 m) ec81416_5232_1_255 (ec81416_5232_1_1417 m)) (ec81416_5232_1_1189 m))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_5232_1_1227 m) ec81416_5232_1_212 Bool.true (nat_lit 120892563514718843656208383) (ec81416_5232_1_1232 m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_5232_1_108 (nat_lit 0) ec81416_5232_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_5232_1_1227 m)) (ec81416_5232_1_1413 m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

private theorem ec81416_5232_1_1905 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1176 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1176 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_5232_1_1176 m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_5232_1_1176 m) (ec81416_5232_1_1904 D J c hc i genericMarker m k a a_1 h))

private theorem ec81416_5232_1_1906 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_5232_1_48 D) (ec81416_5232_1_1166 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_48 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_5232_1_1166 m))) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ (ec81416_5232_1_1781 D m).2.2.2.2.2.2.2.2.2.2.1 ((ec81416_5232_1_1781 D m).1 (ec81416_5232_1_1899 D J c hc i genericMarker m k a a_1 h) (ec81416_5232_1_1904 D J c hc i genericMarker m k a a_1 h))

private theorem ec81416_5232_1_1907 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_937 ec81416_5232_1_959) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1840 D J c i m ec81416_5232_1_937 ec81416_5232_1_959 Bool.true Bool.false (ec81416_5232_1_1844 D J c i m ec81416_5232_1_928 Bool.true (nat_lit 112589990684262399) (ec81416_5232_1_1862 D J c i m (ec81416_5232_1_1211 m) (ec81416_5232_1_1193 m) ec81416_5232_1_638 ec81416_5232_1_812 (ec81416_5232_1_1842 D J c i m (ec81416_5232_1_1198 m) ec81416_5232_1_630 (nat_lit 65536) (ec81416_5232_1_1841 D J c i m ec81416_5232_1_354 (ec81416_5232_1_1198 m) (ec81416_5232_1_1802 D m) (ec81416_5232_1_1854 D J c i m))) (ec81416_5232_1_1833 D J c i m (ec81416_5232_1_1176 m) ec81416_5232_1_151 ec81416_5232_1_569 ec81416_5232_1_522 (ec81416_5232_1_1855 D J c i m ec81416_5232_1_130 (ec81416_5232_1_1176 m) (ec81416_5232_1_694 D) (ec81416_5232_1_1860 D J c i m)) (ec81416_5232_1_1856 D J c i m)) (ec81416_5232_1_1905 D J c hc i genericMarker m k a a_1 h))) (ec81416_5232_1_1844 D J c i m ec81416_5232_1_946 Bool.false (nat_lit 7378697629483820646399) (ec81416_5232_1_1857 D J c i m (ec81416_5232_1_1779 D m) (ec81416_5232_1_1815 D m) ec81416_5232_1_592 ec81416_5232_1_858 (ec81416_5232_1_1841 D J c i m ec81416_5232_1_201 (ec81416_5232_1_1779 D m) (ec81416_5232_1_1774 D m) (ec81416_5232_1_1859 D J c i m)) (ec81416_5232_1_1833 D J c i m (ec81416_5232_1_109 D) (ec81416_5232_1_1198 m) ec81416_5232_1_615 ec81416_5232_1_624 (ec81416_5232_1_1855 D J c i m ec81416_5232_1_315 (ec81416_5232_1_109 D) (ec81416_5232_1_1361 D m) (ec81416_5232_1_1631 D J c i m)) (ec81416_5232_1_1855 D J c i m ec81416_5232_1_354 (ec81416_5232_1_1198 m) (ec81416_5232_1_1802 D m) (ec81416_5232_1_1854 D J c i m))) (ec81416_5232_1_1906 D J c hc i genericMarker m k a a_1 h)))

private theorem ec81416_5232_1_1908 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) ec81416_5232_1_1058 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_1056 ec81416_5232_1_1058) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1840 D J c i m ec81416_5232_1_1056 ec81416_5232_1_1058 Bool.true Bool.false (ec81416_5232_1_1907 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1909 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add ec81416_5232_1_1046 ec81416_5232_1_1064) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1851 D J c i m ec81416_5232_1_1046 ec81416_5232_1_1064 Bool.true Bool.false (ec81416_5232_1_1851 D J c i m ec81416_5232_1_867 ec81416_5232_1_967 Bool.true Bool.true (ec81416_5232_1_1846 D J c i m ec81416_5232_1_860 Bool.true (nat_lit 788129934789836624) (ec81416_5232_1_1849 D J c i m ec81416_5232_1_160 (ec81416_5232_1_1149 i) ec81416_5232_1_559 ec81416_5232_1_702 (ec81416_5232_1_1838 D J c i m ec81416_5232_1_108 ec81416_5232_1_538 (nat_lit 18446744073709551616) (ec81416_5232_1_1843 D J c i m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58153724815590056542583403203723264000)) (ec81416_5232_1_1661 D J c i m))) (ec81416_5232_1_1628 D J c i m) (ec81416_5232_1_1861 D J c i genericMarker))) (ec81416_5232_1_1846 D J c i m ec81416_5232_1_956 Bool.true (nat_lit 12025908428799) (ec81416_5232_1_1849 D J c i m (ec81416_5232_1_1211 m) (ec81416_5232_1_1193 m) ec81416_5232_1_678 ec81416_5232_1_840 (ec81416_5232_1_1838 D J c i m (ec81416_5232_1_1198 m) ec81416_5232_1_664 (nat_lit 65536) (ec81416_5232_1_1843 D J c i m ec81416_5232_1_383 (ec81416_5232_1_1198 m) (ec81416_5232_1_1769 D m) (ec81416_5232_1_1836 D J c i m))) (ec81416_5232_1_1845 D J c i m (ec81416_5232_1_1176 m) ec81416_5232_1_151 ec81416_5232_1_604 ec81416_5232_1_554 (ec81416_5232_1_1847 D J c i m ec81416_5232_1_220 (ec81416_5232_1_1176 m) (ec81416_5232_1_1240 D m) (ec81416_5232_1_1646 D J c i m)) (ec81416_5232_1_1668 D J c i m)) (ec81416_5232_1_1905 D J c hc i genericMarker m k a a_1 h)))) (ec81416_5232_1_1851 D J c i m ec81416_5232_1_986 ec81416_5232_1_982 Bool.false Bool.false (ec81416_5232_1_1846 D J c i m ec81416_5232_1_983 Bool.false (nat_lit 788129934789836799) (ec81416_5232_1_1515 D J c i m (ec81416_5232_1_1779 D m) (ec81416_5232_1_1815 D m) ec81416_5232_1_629 ec81416_5232_1_876 (ec81416_5232_1_1843 D J c i m ec81416_5232_1_300 (ec81416_5232_1_1779 D m) (ec81416_5232_1_1770 D m) (ec81416_5232_1_1839 D J c i m)) (ec81416_5232_1_1845 D J c i m (ec81416_5232_1_109 D) (ec81416_5232_1_1198 m) ec81416_5232_1_640 ec81416_5232_1_668 (ec81416_5232_1_1847 D J c i m ec81416_5232_1_366 (ec81416_5232_1_109 D) (ec81416_5232_1_1385 D m) (ec81416_5232_1_1637 D J c i m)) (ec81416_5232_1_1847 D J c i m ec81416_5232_1_383 (ec81416_5232_1_1198 m) (ec81416_5232_1_1769 D m) (ec81416_5232_1_1836 D J c i m))) (ec81416_5232_1_1906 D J c hc i genericMarker m k a a_1 h))) (ec81416_5232_1_1846 D J c i m ec81416_5232_1_977 Bool.false (nat_lit 788129934789836799) (ec81416_5232_1_1514 D J c i m (ec81416_5232_1_1149 i) (ec81416_5232_1_1807 D m) ec81416_5232_1_706 ec81416_5232_1_849 (ec81416_5232_1_1843 D J c i m ec81416_5232_1_451 (ec81416_5232_1_1149 i) (ec81416_5232_1_1442 D J c m) (ec81416_5232_1_1618 D J c i m)) (ec81416_5232_1_1845 D J c i m (ec81416_5232_1_1779 D m) ec81416_5232_1_467 ec81416_5232_1_628 ec81416_5232_1_568 (ec81416_5232_1_1847 D J c i m ec81416_5232_1_300 (ec81416_5232_1_1779 D m) (ec81416_5232_1_1770 D m) (ec81416_5232_1_1839 D J c i m)) (ec81416_5232_1_1511 D J c i m ec81416_5232_1_455 ec81416_5232_1_548 (nat_lit 1) (ec81416_5232_1_1847 D J c i m ec81416_5232_1_36 ec81416_5232_1_455 ec81416_5232_1_322 (ec81416_5232_1_1658 D J c i m)))) (ec81416_5232_1_1900 D J c hc i genericMarker m k a a_1 h))))

private theorem ec81416_5232_1_1910 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add ec81416_5232_1_1086 ec81416_5232_1_1094) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1746 D J c i genericMarker m a (ec81416_5232_1_1909 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1911 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1505 D J c i m) (Nat.add ec81416_5232_1_1101 ec81416_5232_1_1108) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1748 D J c i genericMarker m a (ec81416_5232_1_1910 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1912 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LE.le Real Real.instLE (ec81416_5232_1_1154 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec81416_5232_1_1784 J i)) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 58153724815590056542583403203723264000) ec81416_5232_1_510 (ec81416_5232_1_1499 D J c i m) (Nat.add ec81416_5232_1_1101 ec81416_5232_1_1108) (ec81416_5232_1_1154 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec81416_5232_1_1784 J i)) ec81416_5232_1_571 (Nat.mul (nat_lit 128) ec81416_5232_1_755) (ec81416_5232_1_1657 D J c i m) (ec81416_5232_1_1838 D J c i m (ec81416_5232_1_1784 J i) ec81416_5232_1_755 (nat_lit 128) (ec81416_5232_1_1843 D J c i m ec81416_5232_1_482 (ec81416_5232_1_1784 J i) (ec81416_5232_1_1471 D J c i m) (ec81416_5232_1_1599 D J c i m))) (nat_lit 655359999) ((by decide +kernel)) Bool.true (ec81416_5232_1_1911 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1913 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_5232_1_1154 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 7) (ec81416_5232_1_1784 J i)) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_78 (nat_lit 7) (ec81416_5232_1_1154 m) (ec81416_5232_1_1784 J i) (ec81416_5232_1_1901 D J c hc i genericMarker m k a a_1 h) (ec81416_5232_1_1912 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1914 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_567 ec81416_5232_1_865) Bool.false :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1848 D J c i m (ec81416_5232_1_1176 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1782 J i) ec81416_5232_1_473) ec81416_5232_1_567 ec81416_5232_1_865 (ec81416_5232_1_1841 D J c i m ec81416_5232_1_130 (ec81416_5232_1_1176 m) (ec81416_5232_1_694 D) (ec81416_5232_1_1860 D J c i m)) (ec81416_5232_1_1833 D J c i m (ec81416_5232_1_1782 J i) ec81416_5232_1_473 ec81416_5232_1_725 ec81416_5232_1_557 (ec81416_5232_1_1855 D J c i m ec81416_5232_1_468 (ec81416_5232_1_1782 J i) (ec81416_5232_1_1835 D J c i m) (ec81416_5232_1_1852 D J c i m)) (ec81416_5232_1_1853 D J c i m (nat_lit 7) (ec81416_5232_1_1858 D J c i m))) (ec81416_5232_1_1913 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1915 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec81416_5232_1_955) Bool.false :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1844 D J c i m ec81416_5232_1_955 Bool.false (nat_lit 112589990684262399) (ec81416_5232_1_1914 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1916 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_953 ec81416_5232_1_966) (Bool.or Bool.false Bool.false) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1840 D J c i m ec81416_5232_1_953 ec81416_5232_1_966 Bool.false Bool.false (ec81416_5232_1_1844 D J c i m ec81416_5232_1_942 Bool.false (nat_lit 7378697629483820646399) (ec81416_5232_1_1848 D J c i m (ec81416_5232_1_1149 i) (ec81416_5232_1_1807 D m) ec81416_5232_1_673 ec81416_5232_1_832 (ec81416_5232_1_1841 D J c i m ec81416_5232_1_431 (ec81416_5232_1_1149 i) (ec81416_5232_1_1419 D J c m) (ec81416_5232_1_1617 D J c i m)) (ec81416_5232_1_1833 D J c i m (ec81416_5232_1_1779 D m) ec81416_5232_1_467 ec81416_5232_1_599 ec81416_5232_1_544 (ec81416_5232_1_1855 D J c i m ec81416_5232_1_201 (ec81416_5232_1_1779 D m) (ec81416_5232_1_1774 D m) (ec81416_5232_1_1859 D J c i m)) (ec81416_5232_1_1853 D J c i m (nat_lit 1) (ec81416_5232_1_1858 D J c i m))) (ec81416_5232_1_1900 D J c hc i genericMarker m k a a_1 h))) (ec81416_5232_1_1915 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1917 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_1056 ec81416_5232_1_1058) (Bool.or Bool.true Bool.false) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1908 D J c hc i genericMarker m k a a_1 h (ec81416_5232_1_1916 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1918 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_1084 ec81416_5232_1_1095) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1840 D J c i m ec81416_5232_1_1084 ec81416_5232_1_1095 Bool.true Bool.true (ec81416_5232_1_1840 D J c i m ec81416_5232_1_981 ec81416_5232_1_1055 Bool.true Bool.true (ec81416_5232_1_1844 D J c i m ec81416_5232_1_978 Bool.true (nat_lit 1638424) (ec81416_5232_1_1862 D J c i m (ec81416_5232_1_1201 i) (ec81416_5232_1_1177 i) ec81416_5232_1_707 ec81416_5232_1_847 (ec81416_5232_1_1842 D J c i m (ec81416_5232_1_1172 i) ec81416_5232_1_681 (nat_lit 65536) (ec81416_5232_1_1841 D J c i m ec81416_5232_1_449 (ec81416_5232_1_1172 i) (ec81416_5232_1_1436 D J c i m) (ec81416_5232_1_1611 D J c i m))) (ec81416_5232_1_1833 D J c i m (ec81416_5232_1_1149 i) ec81416_5232_1_151 ec81416_5232_1_661 ec81416_5232_1_522 (ec81416_5232_1_1850 D J c i m) (ec81416_5232_1_1856 D J c i m)) (ec81416_5232_1_1456 D J c i genericMarker))) (ec81416_5232_1_1840 D J c i m ec81416_5232_1_856 ec81416_5232_1_1014 Bool.true Bool.false (ec81416_5232_1_1844 D J c i m ec81416_5232_1_852 Bool.true (nat_lit 7378585039493134745574) (ec81416_5232_1_1862 D J c i m ec81416_5232_1_160 (ec81416_5232_1_1149 i) ec81416_5232_1_526 ec81416_5232_1_661 (ec81416_5232_1_1842 D J c i m ec81416_5232_1_108 ec81416_5232_1_514 (nat_lit 18446744073709551616) (ec81416_5232_1_1841 D J c i m (nat_lit 1) ec81416_5232_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 544443479398527765070345993783411435110400)) (ec81416_5232_1_1648 D J c i m))) (ec81416_5232_1_1850 D J c i m) (ec81416_5232_1_1861 D J c i genericMarker))) (ec81416_5232_1_1844 D J c i m ec81416_5232_1_1008 Bool.false (nat_lit 112589990684262399) (ec81416_5232_1_1857 D J c i m (ec81416_5232_1_1782 J i) (ec81416_5232_1_1794 J i) ec81416_5232_1_713 ec81416_5232_1_896 (ec81416_5232_1_1841 D J c i m ec81416_5232_1_468 (ec81416_5232_1_1782 J i) (ec81416_5232_1_1835 D J c i m) (ec81416_5232_1_1852 D J c i m)) (ec81416_5232_1_1833 D J c i m (ec81416_5232_1_99 J) (ec81416_5232_1_1149 i) ec81416_5232_1_741 ec81416_5232_1_661 (ec81416_5232_1_1855 D J c i m ec81416_5232_1_486 (ec81416_5232_1_99 J) (ec81416_5232_1_1469 D J c i m) (ec81416_5232_1_1480 D J c i m)) (ec81416_5232_1_1850 D J c i m)) (ec81416_5232_1_1903 D J c hc i genericMarker m k a a_1 h))))) (ec81416_5232_1_1917 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1919 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_5232_1_1478 D J c i m) (Nat.add ec81416_5232_1_1102 ec81416_5232_1_1107) (Bool.or Bool.true Bool.true) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1754 D J c i genericMarker m (ec81416_5232_1_1918 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1920 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (Nat.add ec81416_5232_1_1102 ec81416_5232_1_1107)) Bool.true → False :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 544443479398527765070345993783411435110400) ec81416_5232_1_495 (ec81416_5232_1_1473 D J c i m) (Nat.add ec81416_5232_1_1102 ec81416_5232_1_1107) (ec81416_5232_1_1919 D J c hc i genericMarker m k a a_1 h)

private theorem ec81416_5232_1_1921 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) → False :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) (h : Not (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k))) ↦ ec81416_5232_1_1920 D J c hc i genericMarker m k a a_1 h ((by decide +kernel))

private theorem ec81416_5232_1_1922 :
    ∀ (D J : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i → ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 i J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k) → ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k) :=
  fun (D J : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_5232_1_4 (ec81416_5232_1_1066 D J c) i) (m k : Real) (a : @Eq Real m (ec81416_5232_1_325 i J)) (a_1 : ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 i ec81416_5232_1_59)) (ec81416_5232_1_492 k)) ↦ @Classical.byContradiction (ec81416_5232_1_23 (ec81416_5232_1_1231 D m k) (ec81416_5232_1_1119 c k)) (ec81416_5232_1_1921 D J c hc i genericMarker m k a a_1)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma low_polylog_q846_oai (D J : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ m k : ℝ, m = b ^ J → m * b ^ 2 ≤ 2 * k →
      m * (log (m ^ 100)) ^ D + log (k ^ 2) ≤ c * k := by
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Real ec81416_5232_1_4 (fun (b : Real) ↦ ∀ (m k : Real), @Eq Real m (ec81416_5232_1_325 b J) → ec81416_5232_1_23 (ec81416_5232_1_136 m (ec81416_5232_1_325 b ec81416_5232_1_59)) (ec81416_5232_1_492 k) → ec81416_5232_1_23 (ec81416_5232_1_117 (ec81416_5232_1_136 m (ec81416_5232_1_325 (Real.log (ec81416_5232_1_325 m ec81416_5232_1_86)) D)) (Real.log (ec81416_5232_1_325 k ec81416_5232_1_59))) (ec81416_5232_1_173 c k)) (ec81416_5232_1_1066 D J c) (ec81416_5232_1_1922 D J c hc))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.low_polylog_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.low_polylog_q846_oai
