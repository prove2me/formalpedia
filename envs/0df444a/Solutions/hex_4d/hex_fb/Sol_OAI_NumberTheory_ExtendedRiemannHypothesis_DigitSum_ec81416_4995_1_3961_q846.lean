-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3961_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:57:30.87997+00:00
-- url     : https://prove2.me/submissions/03316515-44bc-407c-873a-5cb04c7a578d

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
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_01.hex_20.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_mul_q846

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

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem div (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
    (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x / y) 1 (s != t) (n * q) (d * p) := by
  rw [div_eq_mul_inv]; exact mul_q846 _ _ _ _ _ _ _ _ h (inv _ _ _ _ g)

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem rpow_rules (b : Bool) (x y : ℝ) :
    (0 ≤ x → 0 ≤ x ^ y) ∧ (0 < x → 0 < x ^ y) ∧
    (0 ≤ x → L b (x ^ y) = y * L b x) ∧
    (0 ≤ y → y ≤ 0 → x ^ y = 1) ∧
    (0 ≤ x → x ≤ 0 → y < 0 → x ^ y = 0) ∧
    (0 ≤ x → x ≤ 0 → 0 < y → x ^ y = 0) := by
  refine ⟨fun h => Real.rpow_nonneg h _, fun h => Real.rpow_pos_of_pos h _, ?_,
    fun h k => by simp [le_antisymm k h],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne']⟩
  intro h
  rcases h.eq_or_lt with h|h
  · by_cases e : y = 0
    · simp [e, L_eq]
    · simp [← h, Real.zero_rpow e, L_eq]
  · rw [L_eq, L_eq, Real.log_rpow h, mul_div_assoc]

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

theorem sqrt_rule (x : ℝ) :
    Real.sqrt x = (max 0 x) ^ (1 / (2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  rcases le_total 0 x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]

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

theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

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

private theorem ec81416_4995_1_92 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec81416_4995_1_116 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec81416_4995_1_159 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec81416_4995_1_116 (nat_lit 64)

private theorem ec81416_4995_1_172 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec81416_4995_1_116 (nat_lit 0)

private theorem ec81416_4995_1_200 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s ec81416_4995_1_105 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_204 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec81416_4995_1_105 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_205 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_214 :
    ∀ (y : Real), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 y)) (And (@LE.le Real Real.instLE y (@Max.max Real Real.instMax ec81416_4995_1_177 y)) (And (@LE.le Real Real.instLE ec81416_4995_1_177 y → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 y) y) (@LE.le Real Real.instLE y ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 y) ec81416_4995_1_177))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules ec81416_4995_1_177

private theorem ec81416_4995_1_216 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_221 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_296 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s ec81416_4995_1_218 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_308 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_312 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec81416_4995_1_218 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_336 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_337 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec81416_4995_1_218 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_350 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_365 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_366 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s ec81416_4995_1_208 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_368 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_218) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_4995_1_218

private theorem ec81416_4995_1_379 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 108) ec81416_4995_1_208 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_524 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_273 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec81416_4995_1_529 :
    @LE.le Real Real.instLE ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec81416_4995_1_969 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec81416_4995_1_741) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec81416_4995_1_153)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec81416_4995_1_741 ec81416_4995_1_153 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec81416_4995_1_1063 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec81416_4995_1_1049

private theorem ec81416_4995_1_1076 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec81416_4995_1_153 ec81416_4995_1_741) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@bne Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) Bool.false Bool.false) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 1)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 2)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.div ec81416_4995_1_153 ec81416_4995_1_741 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 2) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec81416_4995_1_1165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 d t :=
  ec81416_4995_1_350 ec81416_4995_1_967

private theorem ec81416_4995_1_1167 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  ec81416_4995_1_308 ec81416_4995_1_967

private theorem ec81416_4995_1_1168 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 ec81416_4995_1_208 ec81416_4995_1_967 :=
  ec81416_4995_1_366 ec81416_4995_1_967

private theorem ec81416_4995_1_1169 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208 d) :=
  ec81416_4995_1_381 ec81416_4995_1_967

private theorem ec81416_4995_1_1180 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1166

private theorem ec81416_4995_1_1217 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

private theorem ec81416_4995_1_1222 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112

private theorem ec81416_4995_1_1224 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112

private theorem ec81416_4995_1_1226 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

private theorem ec81416_4995_1_1227 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 ec81416_4995_1_147 ec81416_4995_1_1127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

private theorem ec81416_4995_1_1228 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 ec81416_4995_1_134 ec81416_4995_1_1112 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112

private theorem ec81416_4995_1_1237 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1221

private theorem ec81416_4995_1_1239 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1221

private theorem ec81416_4995_1_1254 :
    ∀ (D : Nat) (c x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_4995_1_1250 D c) → @LE.le Real Real.instLE y (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1257 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (ec81416_4995_1_1250 D c) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1261 :
    ∀ (D : Nat) (c x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_4995_1_1250 D c) → @LE.le Real Real.instLE x (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1269 :
    ∀ (D : Nat) (c x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_4995_1_1250 D c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_4995_1_1250 D c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_4995_1_1250 D c)) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec81416_4995_1_1250 D c) (nat_lit 1048576)

private theorem ec81416_4995_1_1277 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n x → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) x :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1281 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1292 :
    ∀ (D : Nat) (c c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1415 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 ec81416_4995_1_208 ec81416_4995_1_1298 :=
  ec81416_4995_1_366 ec81416_4995_1_1298

private theorem ec81416_4995_1_1418 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 d t :=
  ec81416_4995_1_350 ec81416_4995_1_1298

private theorem ec81416_4995_1_1420 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208 d) :=
  ec81416_4995_1_381 ec81416_4995_1_1298

private theorem ec81416_4995_1_1421 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  ec81416_4995_1_308 ec81416_4995_1_1298

private theorem ec81416_4995_1_1432 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1419

private theorem ec81416_4995_1_1433 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1419

private theorem ec81416_4995_1_1531 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

private theorem ec81416_4995_1_1536 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_130 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

private theorem ec81416_4995_1_1537 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_130 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

private theorem ec81416_4995_1_1749 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1750 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) d t :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1751 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1753 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1756 :
    ∀ (D : Nat) (c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_1754 D c)

private theorem ec81416_4995_1_1757 :
    ∀ (D : Nat) (c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_1754 D c) (Nat.add k l) Bool.false :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_1754 D c)

private theorem ec81416_4995_1_1813 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 ec81416_4995_1_129 ec81416_4995_1_756 :=
  ec81416_4995_1_1165 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_756 ec81416_4995_1_1168

private theorem ec81416_4995_1_1872 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 ec81416_4995_1_88 ec81416_4995_1_489 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489 ec81416_4995_1_1227

private theorem ec81416_4995_1_1875 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 ec81416_4995_1_70 ec81416_4995_1_433 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 ec81416_4995_1_70 ec81416_4995_1_763 ec81416_4995_1_433 ec81416_4995_1_1228

private theorem ec81416_4995_1_1915 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (ec81416_4995_1_617 D c) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1254 D c ec81416_4995_1_963 (ec81416_4995_1_617 D c) (ec81416_4995_1_1257 D c)

private theorem ec81416_4995_1_1920 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE ec81416_4995_1_963 (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1261 D c ec81416_4995_1_963 (ec81416_4995_1_617 D c) (ec81416_4995_1_1257 D c)

private theorem ec81416_4995_1_1979 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 ec81416_4995_1_129 ec81416_4995_1_1125 :=
  ec81416_4995_1_1418 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_1125 ec81416_4995_1_1415

private theorem ec81416_4995_1_1996 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 ec81416_4995_1_68 ec81416_4995_1_418 :=
  ec81416_4995_1_1165 ec81416_4995_1_68 ec81416_4995_1_90 ec81416_4995_1_418 ec81416_4995_1_1813

private theorem ec81416_4995_1_2037 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_56 ec81416_4995_1_429 :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)

private theorem ec81416_4995_1_2087 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_50 c))) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ (ec81416_4995_1_1269 D c (ec81416_4995_1_50 c) (ec81416_4995_1_1261 D c (ec81416_4995_1_148 c) (ec81416_4995_1_246 D) (ec81416_4995_1_1915 D c))).2

private theorem ec81416_4995_1_2094 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 ec81416_4995_1_68 ec81416_4995_1_418 :=
  ec81416_4995_1_1418 ec81416_4995_1_68 ec81416_4995_1_763 ec81416_4995_1_418 ec81416_4995_1_1979

private theorem ec81416_4995_1_2106 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_97 ec81416_4995_1_1073 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1750 D c ec81416_4995_1_97 (ec81416_4995_1_1250 D c) ec81416_4995_1_1073 (ec81416_4995_1_1753 D c)

private theorem ec81416_4995_1_2108 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_741) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ (ec81416_4995_1_1269 D c ec81416_4995_1_741 (ec81416_4995_1_1254 D c ec81416_4995_1_263 ec81416_4995_1_779 (ec81416_4995_1_1920 D c))).1

private theorem ec81416_4995_1_2149 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_48 ec81416_4995_1_493 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1750 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2106 D c)

private theorem ec81416_4995_1_2203 :
    @LT.lt Real Real.instLT ec81416_4995_1_819 ec81416_4995_1_288 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 (Nat.add ec81416_4995_1_440 ec81416_4995_1_307) ec81416_4995_1_819 ec81416_4995_1_288 (Nat.mul (nat_lit 10) ec81416_4995_1_363) (Nat.mul (nat_lit 7) ec81416_4995_1_233) (ec81416_4995_1_1237 ec81416_4995_1_763 ec81416_4995_1_363 (nat_lit 10) (ec81416_4995_1_1226 ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489 ec81416_4995_1_1227)) (ec81416_4995_1_1239 ec81416_4995_1_153 ec81416_4995_1_233 (nat_lit 7) (ec81416_4995_1_1217 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_4995_1_1872)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1221 ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_440 ec81416_4995_1_307 (ec81416_4995_1_1239 ec81416_4995_1_763 ec81416_4995_1_377 (nat_lit 100) (ec81416_4995_1_1217 ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489 ec81416_4995_1_1227)) (ec81416_4995_1_1237 ec81416_4995_1_153 ec81416_4995_1_182 (nat_lit 70) (ec81416_4995_1_1226 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_4995_1_1872)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec81416_4995_1_2206 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_763 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec81416_4995_1_134 ec81416_4995_1_1112 (Nat.add ec81416_4995_1_530 ec81416_4995_1_769) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_763 (nat_lit 0) (ec81416_4995_1_162 ec81416_4995_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec81416_4995_1_1220) (ec81416_4995_1_1222 ec81416_4995_1_70 ec81416_4995_1_763 ec81416_4995_1_433 ec81416_4995_1_1228) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_4995_1_1220 ec81416_4995_1_530 ec81416_4995_1_769 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_4995_1_1220 ec81416_4995_1_360 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec81416_4995_1_1220 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec81416_4995_1_1220) (ec81416_4995_1_1224 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec81416_4995_1_1875) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1220 ec81416_4995_1_254 ec81416_4995_1_805 ec81416_4995_1_334 ec81416_4995_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1220 ec81416_4995_1_153 ec81416_4995_1_213 (nat_lit 69) (ec81416_4995_1_1222 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec81416_4995_1_1875)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1220 ec81416_4995_1_763 ec81416_4995_1_345 (nat_lit 100) (ec81416_4995_1_1224 ec81416_4995_1_70 ec81416_4995_1_763 ec81416_4995_1_433 ec81416_4995_1_1228)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))

private theorem ec81416_4995_1_2214 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) (Nat.add ec81416_4995_1_526 ec81416_4995_1_737) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) (nat_lit 0) (ec81416_4995_1_161 ec81416_4995_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_1535 D c)) (ec81416_4995_1_1536 D c ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_1535 D c) ec81416_4995_1_526 ec81416_4995_1_737 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_1535 D c) ec81416_4995_1_346 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_1535 D c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_1535 D c)) (ec81416_4995_1_1537 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_4995_1_2037 D c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_1535 D c) ec81416_4995_1_292 (ec81416_4995_1_1250 D c) ec81416_4995_1_348 ec81416_4995_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_1535 D c) ec81416_4995_1_153 ec81416_4995_1_223 (nat_lit 1048576) (ec81416_4995_1_1536 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_4995_1_2037 D c))) (ec81416_4995_1_1537 D c ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)) (ec81416_4995_1_1269 D c ec81416_4995_1_153 (ec81416_4995_1_1261 D c ec81416_4995_1_263 ec81416_4995_1_779 (ec81416_4995_1_1920 D c))).1)))

private theorem ec81416_4995_1_2215 :
    @LT.lt Real Real.instLT ec81416_4995_1_301 ec81416_4995_1_170 :=
  ec81416_4995_1_379 ec81416_4995_1_967 (Nat.add ec81416_4995_1_904 ec81416_4995_1_916) ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_480 ec81416_4995_1_569 (ec81416_4995_1_1180 ec81416_4995_1_153 ec81416_4995_1_311 (nat_lit 7) (ec81416_4995_1_1167 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_1996)) (ec81416_4995_1_1180 ec81416_4995_1_90 ec81416_4995_1_506 (nat_lit 10) (ec81416_4995_1_1167 ec81416_4995_1_68 ec81416_4995_1_90 ec81416_4995_1_418 ec81416_4995_1_1813)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_4995_1_1166 ec81416_4995_1_904 ec81416_4995_1_916 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1166 ec81416_4995_1_164 ec81416_4995_1_288 ec81416_4995_1_655 ec81416_4995_1_500 (ec81416_4995_1_1180 ec81416_4995_1_93 ec81416_4995_1_582 (nat_lit 10) (ec81416_4995_1_1167 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_756 ec81416_4995_1_1168)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1166 ec81416_4995_1_153 ec81416_4995_1_387 (nat_lit 7) (ec81416_4995_1_1169 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_1996)) (ec81416_4995_1_379 ec81416_4995_1_1298 (Nat.add ec81416_4995_1_867 ec81416_4995_1_920) ec81416_4995_1_164 ec81416_4995_1_288 (Nat.mul (nat_lit 10) ec81416_4995_1_589) ec81416_4995_1_480 (ec81416_4995_1_1432 ec81416_4995_1_93 ec81416_4995_1_589 (nat_lit 10) (ec81416_4995_1_1420 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_1125 ec81416_4995_1_1415)) (ec81416_4995_1_1433 ec81416_4995_1_153 ec81416_4995_1_311 (nat_lit 7) (ec81416_4995_1_1421 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_2094)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_4995_1_1419 ec81416_4995_1_867 ec81416_4995_1_920 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1419 ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_569 ec81416_4995_1_500 (ec81416_4995_1_1433 ec81416_4995_1_763 ec81416_4995_1_506 (nat_lit 10) (ec81416_4995_1_1421 ec81416_4995_1_68 ec81416_4995_1_763 ec81416_4995_1_418 ec81416_4995_1_1979)) (ec81416_4995_1_1432 ec81416_4995_1_153 ec81416_4995_1_387 (nat_lit 7) (ec81416_4995_1_1420 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_2094)) ec81416_4995_1_2203) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_4995_1_1419 ec81416_4995_1_838 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec81416_4995_1_1419 ec81416_4995_1_93 ec81416_4995_1_763 ec81416_4995_1_582 ec81416_4995_1_442 (ec81416_4995_1_1421 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_1125 ec81416_4995_1_1415) (ec81416_4995_1_1420 ec81416_4995_1_68 ec81416_4995_1_763 ec81416_4995_1_418 ec81416_4995_1_1979) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_4995_1_1166 ec81416_4995_1_855 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec81416_4995_1_1166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_93) ec81416_4995_1_90 ec81416_4995_1_589 ec81416_4995_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec81416_4995_1_1166 ec81416_4995_1_93 ec81416_4995_1_589 (ec81416_4995_1_1169 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_756 ec81416_4995_1_1168)) (ec81416_4995_1_1169 ec81416_4995_1_68 ec81416_4995_1_90 ec81416_4995_1_418 ec81416_4995_1_1813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)))))

private theorem ec81416_4995_1_2216 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1749 D c

private theorem ec81416_4995_1_2217 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1753 D c

private theorem ec81416_4995_1_2219 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_741) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2108 D c

private theorem ec81416_4995_1_2220 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1751 D c

private theorem ec81416_4995_1_2221 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_50 c))) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2087 D c

private theorem ec81416_4995_1_2224 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n x → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) x :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1277 D c

private theorem ec81416_4995_1_2225 :
    ∀ (D : Nat) (c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1756 D c

private theorem ec81416_4995_1_2226 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_97 ec81416_4995_1_1073 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2106 D c

private theorem ec81416_4995_1_2227 :
    ∀ (D : Nat) (c c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1292 D c

private theorem ec81416_4995_1_2231 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2214 D c

private theorem ec81416_4995_1_2232 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1281 D c

private theorem ec81416_4995_1_2233 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_48 ec81416_4995_1_493 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2149 D c

private theorem ec81416_4995_1_2234 :
    ∀ (D : Nat) (c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_1754 D c) (Nat.add k l) Bool.false :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1757 D c

private theorem ec81416_4995_1_2238 :
    ∀ (c k : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) k → @LE.le Real Real.instLE k (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k))))))))))))) :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false c k

private theorem ec81416_4995_1_2239 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i))) (And (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i))) (And (@LE.le Real Real.instLE ec81416_4995_1_177 (ec81416_4995_1_2229 i) → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) (ec81416_4995_1_2229 i)) (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) ec81416_4995_1_177))) :=
  fun (i : Nat) ↦ ec81416_4995_1_214 (ec81416_4995_1_2229 i)

private theorem ec81416_4995_1_2243 :
    ∀ (i : Nat), @Eq Real (Real.sqrt (ec81416_4995_1_2229 i)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2229 i)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sqrt_rule (ec81416_4995_1_2229 i)

private theorem ec81416_4995_1_2247 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i))) (And (@LE.le Real Real.instLE ec81416_4995_1_177 (ec81416_4995_1_2229 i) → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) (ec81416_4995_1_2229 i)) (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) ec81416_4995_1_177)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2239 i).2

private theorem ec81416_4995_1_2248 :
    ∀ (i : Nat), @LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2239 i).1

private theorem ec81416_4995_1_2250 :
    ∀ (i : Nat) (k : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) k (ec81416_4995_1_2229 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add k (ec81416_4995_1_2229 i)) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule k (ec81416_4995_1_2229 i)

private theorem ec81416_4995_1_2254 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i))) (And (@LE.le Real Real.instLE (ec81416_4995_1_2242 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i))) (And (@LE.le Real Real.instLE ec81416_4995_1_177 (ec81416_4995_1_2242 i) → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) (ec81416_4995_1_2242 i)) (@LE.le Real Real.instLE (ec81416_4995_1_2242 i) ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) ec81416_4995_1_177))) :=
  fun (i : Nat) ↦ ec81416_4995_1_214 (ec81416_4995_1_2242 i)

private theorem ec81416_4995_1_2257 :
    ∀ (i : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2245 i)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2245 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2245 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  fun (i : Nat) ↦ ec81416_4995_1_172 (ec81416_4995_1_2245 i)

private theorem ec81416_4995_1_2262 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2247 i).1

private theorem ec81416_4995_1_2263 :
    ∀ (i : Nat), @Eq Real (Real.sqrt (ec81416_4995_1_2242 i)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2242 i)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sqrt_rule (ec81416_4995_1_2242 i)

private theorem ec81416_4995_1_2264 :
    ∀ (i : Nat), @LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2254 i).1

private theorem ec81416_4995_1_2271 :
    ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero k :=
  fun (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 k OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule a

private theorem ec81416_4995_1_2283 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_4995_1_2237 i) ec81416_4995_1_1049

private theorem ec81416_4995_1_2284 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2283 i).2

private theorem ec81416_4995_1_2287 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_4995_1_2256 i) ec81416_4995_1_1049

private theorem ec81416_4995_1_2289 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_127 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)

private theorem ec81416_4995_1_2291 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) ec81416_4995_1_127 (ec81416_4995_1_2261 k) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)

private theorem ec81416_4995_1_2293 :
    ∀ (i : Nat) (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) → @LE.le Real Real.instLE (ec81416_4995_1_2272 i) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i)

private theorem ec81416_4995_1_2296 :
    ∀ (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_127 d) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k)

private theorem ec81416_4995_1_2304 :
    ∀ (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) k ec81416_4995_1_96)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_4995_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k)) :=
  fun (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false k ec81416_4995_1_96 ((by decide +kernel))).2.2.1

private theorem ec81416_4995_1_2305 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2256 i) → @LE.le Real Real.instLE (ec81416_4995_1_2256 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2287 i).2

private theorem ec81416_4995_1_2315 :
    ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2303 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2303 k)

private theorem ec81416_4995_1_2318 :
    ∀ (c : Real) (i : Nat) (k : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i)) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i)

private theorem ec81416_4995_1_2344 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (ec81416_4995_1_2265 i)) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_4995_1_1063 (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_4995_1_1076

private theorem ec81416_4995_1_2354 :
    ∀ (c k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec81416_4995_1_85 (ec81416_4995_1_2292 c k) ec81416_4995_1_85 (ec81416_4995_1_2292 c k) :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec81416_4995_1_85 (ec81416_4995_1_2292 c k)

private theorem ec81416_4995_1_2355 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ (ec81416_4995_1_2238 c k).1 hc (ec81416_4995_1_2271 k a)

private theorem ec81416_4995_1_2364 :
    ∀ (c k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2338 c k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2338 c k)

private theorem ec81416_4995_1_2368 :
    ∀ (D i : Nat) (k : Real), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast D) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2286 i k)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2286 i k) → @LE.le Real Real.instLE (ec81416_4995_1_2286 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast D) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (D i : Nat) (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec81416_4995_1_2286 i k) D).2.2

private theorem ec81416_4995_1_2372 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (ec81416_4995_1_2281 i)) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_4995_1_1063 (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_4995_1_1076

private theorem ec81416_4995_1_2376 :
    ∀ (i : Nat) (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2259 i k) ec81416_4995_1_144)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_4995_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2259 i k))) :=
  fun (i : Nat) (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec81416_4995_1_2259 i k) ec81416_4995_1_144 ((by decide +kernel))).2.2.1

private theorem ec81416_4995_1_2393 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2284 i).2.1 (ec81416_4995_1_2248 i)

private theorem ec81416_4995_1_2394 :
    ∀ (i : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2287 i).1 (ec81416_4995_1_2264 i)

private theorem ec81416_4995_1_2397 :
    ∀ (D i : Nat) (k : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LT.lt Real Real.instLT (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LE.le Real Real.instLE (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LE.le Real Real.instLE (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LE.le Real Real.instLE (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_91 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2325 i k)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_91 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2325 i k)))))))))))))) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)

private theorem ec81416_4995_1_2401 :
    ∀ (D i : Nat) (k : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2236 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2236 k)) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2236 k)

private theorem ec81416_4995_1_2404 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_357 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)

private theorem ec81416_4995_1_2405 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)

private theorem ec81416_4995_1_2407 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2242 i) (ec81416_4995_1_2273 i) (ec81416_4995_1_2243 i)

private theorem ec81416_4995_1_2410 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2305 i).2.1 (ec81416_4995_1_2264 i)

private theorem ec81416_4995_1_2415 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_357 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)

private theorem ec81416_4995_1_2416 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_357 (ec81416_4995_1_2369 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)

private theorem ec81416_4995_1_2419 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_124 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)

private theorem ec81416_4995_1_2421 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_296 (ec81416_4995_1_2409 i k)

private theorem ec81416_4995_1_2422 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) d t :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_336 (ec81416_4995_1_2409 i k)

private theorem ec81416_4995_1_2423 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 d) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_368 (ec81416_4995_1_2409 i k)

private theorem ec81416_4995_1_2427 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2428 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2431 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)

private theorem ec81416_4995_1_2432 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2434 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 d) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_365 (ec81416_4995_1_2409 i k)

private theorem ec81416_4995_1_2435 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2417 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2436 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2417 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2417 i)

private theorem ec81416_4995_1_2439 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_124 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)

private theorem ec81416_4995_1_2441 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2424 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2424 i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2424 i k) (Nat.add k_1 l) Bool.true :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2424 i k)

private theorem ec81416_4995_1_2444 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2429 i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2429 i k)

private theorem ec81416_4995_1_2445 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2429 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2429 i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2429 i k)

private theorem ec81416_4995_1_2450 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2429 i k)

private theorem ec81416_4995_1_2455 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2253 i) (ec81416_4995_1_2278 i) (ec81416_4995_1_2263 i)

private theorem ec81416_4995_1_2456 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_221 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2459 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) ec81416_4995_1_105 (ec81416_4995_1_2448 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_200 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2464 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_205 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2477 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2253 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2278 i)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2253 i) (ec81416_4995_1_2278 i) (ec81416_4995_1_2263 i)

private theorem ec81416_4995_1_2478 :
    ∀ (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) ec81416_4995_1_52 ec81416_4995_1_447 :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)

private theorem ec81416_4995_1_2486 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i) ec81416_4995_1_105 (ec81416_4995_1_2480 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_200 (ec81416_4995_1_2480 i)

private theorem ec81416_4995_1_2488 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_221 (ec81416_4995_1_2480 i)

private theorem ec81416_4995_1_2491 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_205 (ec81416_4995_1_2480 i)

private theorem ec81416_4995_1_2510 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k)) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ (ec81416_4995_1_2238 c k).2.2.2.2.2.2.2.2.2.2.1 (ec81416_4995_1_2355 c hc k a)

private theorem ec81416_4995_1_2520 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2223 c k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2223 c k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2223 c k)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2223 c k) (ec81416_4995_1_2355 c hc k a))

private theorem ec81416_4995_1_2526 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_368 (ec81416_4995_1_2518 c i k)

private theorem ec81416_4995_1_2528 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_296 (ec81416_4995_1_2518 c i k)

private theorem ec81416_4995_1_2530 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) d t :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_336 (ec81416_4995_1_2518 c i k)

private theorem ec81416_4995_1_2544 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_365 (ec81416_4995_1_2518 c i k)

private theorem ec81416_4995_1_2554 :
    ∀ (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2529 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2529 c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) (Nat.add k_1 l) Bool.false :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2529 c i k)

private theorem ec81416_4995_1_2560 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2529 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2529 c i k)

private theorem ec81416_4995_1_2563 :
    ∀ (i : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2278 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2278 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2278 i)).2.1 (ec81416_4995_1_2394 i)

private theorem ec81416_4995_1_2566 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2529 c i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2529 c i k)

private theorem ec81416_4995_1_2573 :
    ∀ (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2529 c i k)

private theorem ec81416_4995_1_2588 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_211 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)

private theorem ec81416_4995_1_2589 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_64 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2232 D c (nat_lit 2) (ec81416_4995_1_64 i) (@id (ec81416_4995_1_1300 D c (ec81416_4995_1_64 i)) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec81416_4995_1_62 (ec81416_4995_1_1381 D c) (ec81416_4995_1_1441 D c) i genericMarker.1.2.1.1.1.1))

private theorem ec81416_4995_1_2590 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)

private theorem ec81416_4995_1_2591 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_211 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)

private theorem ec81416_4995_1_2592 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k)

private theorem ec81416_4995_1_2605 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2606 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2612 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2597 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2597 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2597 i k)

private theorem ec81416_4995_1_2615 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_226 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2616 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_226 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2618 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_198 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2622 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_198 (ec81416_4995_1_2579 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2625 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2626 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2601 i k)

private theorem ec81416_4995_1_2629 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_4995_1_2279 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_4995_1_2265 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_4995_1_2344 i)

private theorem ec81416_4995_1_2630 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2601 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2601 i k)

private theorem ec81416_4995_1_2631 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_198 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2633 :
    ∀ (i : Nat) (k y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2601 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2601 i k) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2601 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2601 i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec81416_4995_1_2635 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2621 i)

private theorem ec81416_4995_1_2639 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2621 i)

private theorem ec81416_4995_1_2640 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) ec81416_4995_1_371 (ec81416_4995_1_2608 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)

private theorem ec81416_4995_1_2641 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_371 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)

private theorem ec81416_4995_1_2643 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_371 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)

private theorem ec81416_4995_1_2644 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)

private theorem ec81416_4995_1_2646 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_325 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2648 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2649 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2651 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_4995_1_2302 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_4995_1_2281 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_4995_1_2302 i) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_4995_1_2372 i)

private theorem ec81416_4995_1_2652 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_325 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2653 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2654 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2657 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_325 (ec81416_4995_1_2620 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2659 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2645 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2660 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2645 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2645 i)

private theorem ec81416_4995_1_2662 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2664 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2665 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2666 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2667 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2672 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2232 D c (nat_lit 1) (ec81416_4995_1_2245 i) (ec81416_4995_1_2589 D c i genericMarker)

private theorem ec81416_4995_1_2673 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) ec81416_4995_1_153 ec81416_4995_1_445 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_445) :=
  fun (i : Nat) ↦ ec81416_4995_1_2664 i ec81416_4995_1_153 ec81416_4995_1_445

private theorem ec81416_4995_1_2700 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_376 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2701 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2702 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_376 (ec81416_4995_1_2676 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2704 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_376 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2705 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2706 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2707 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2708 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2709 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2711 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_242 ec81416_4995_1_1362 :=
  fun (i : Nat) ↦ ec81416_4995_1_2405 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)

private theorem ec81416_4995_1_2716 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) ec81416_4995_1_153 ec81416_4995_1_572 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_572) :=
  fun (i : Nat) ↦ ec81416_4995_1_2707 i ec81416_4995_1_153 ec81416_4995_1_572

private theorem ec81416_4995_1_2725 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) ec81416_4995_1_87 ec81416_4995_1_413 :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)

private theorem ec81416_4995_1_2727 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2224 D c (nat_lit 1) (ec81416_4995_1_2272 i) (ec81416_4995_1_2672 D c i genericMarker)

private theorem ec81416_4995_1_2728 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2227 D c (ec81416_4995_1_2245 i) (ec81416_4995_1_2231 D c) (ec81416_4995_1_2224 D c (nat_lit 2) (ec81416_4995_1_2245 i) (ec81416_4995_1_2589 D c i genericMarker))

private theorem ec81416_4995_1_2729 :
    ∀ (i : Nat), @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) (ec81416_4995_1_2242 i) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2254 i).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) ((ec81416_4995_1_2283 i).1 (ec81416_4995_1_2248 i)) (ec81416_4995_1_2407 i))

private theorem ec81416_4995_1_2734 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) ec81416_4995_1_105 (ec81416_4995_1_2312 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2422 i k ec81416_4995_1_105 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k) (ec81416_4995_1_2421 i k)

private theorem ec81416_4995_1_2740 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2259 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 ec81416_4995_1_105) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2434 i k ec81416_4995_1_105 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k) (ec81416_4995_1_2421 i k)

private theorem ec81416_4995_1_2744 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2728 D c i genericMarker)

private theorem ec81416_4995_1_2749 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) ec81416_4995_1_12 (ec81416_4995_1_2327 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_216 (ec81416_4995_1_2448 i) ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)

private theorem ec81416_4995_1_2755 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2224 D c (nat_lit 0) (ec81416_4995_1_2299 i) (ec81416_4995_1_2232 D c (nat_lit 0) (ec81416_4995_1_2272 i) (ec81416_4995_1_2672 D c i genericMarker))

private theorem ec81416_4995_1_2756 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2227 D c (ec81416_4995_1_2272 i) (ec81416_4995_1_2231 D c) (ec81416_4995_1_2727 D c i genericMarker)

private theorem ec81416_4995_1_2759 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_143 ec81416_4995_1_828 :=
  fun (i : Nat) ↦ ec81416_4995_1_2405 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i)

private theorem ec81416_4995_1_2763 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2480 i) ec81416_4995_1_12 (ec81416_4995_1_2336 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_216 (ec81416_4995_1_2480 i) ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i)

private theorem ec81416_4995_1_2775 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_124 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2419 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284)) (ec81416_4995_1_2725 i k)

private theorem ec81416_4995_1_2789 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2237 i) (ec81416_4995_1_2245 i) ((ec81416_4995_1_2247 i).2.1 (ec81416_4995_1_2744 D c i genericMarker))

private theorem ec81416_4995_1_2794 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) (ec81416_4995_1_2253 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 ec81416_4995_1_105) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2526 c i k ec81416_4995_1_105 (ec81416_4995_1_2253 i) (ec81416_4995_1_2440 c i k) (ec81416_4995_1_2528 c i k)

private theorem ec81416_4995_1_2800 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) ec81416_4995_1_105 (ec81416_4995_1_2440 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2530 c i k ec81416_4995_1_105 (ec81416_4995_1_2253 i) (ec81416_4995_1_2440 c i k) (ec81416_4995_1_2528 c i k)

private theorem ec81416_4995_1_2806 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) (ec81416_4995_1_2245 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 ec81416_4995_1_12) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2423 i k ec81416_4995_1_12 (ec81416_4995_1_2245 i) (ec81416_4995_1_2246 k) (ec81416_4995_1_2734 i k)

private theorem ec81416_4995_1_2807 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k) ec81416_4995_1_12 (ec81416_4995_1_2246 k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2422 i k ec81416_4995_1_12 (ec81416_4995_1_2245 i) (ec81416_4995_1_2246 k) (ec81416_4995_1_2734 i k)

private theorem ec81416_4995_1_2809 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) ec81416_4995_1_121 (ec81416_4995_1_2350 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2592 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)

private theorem ec81416_4995_1_2811 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_138 (ec81416_4995_1_2504 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2606 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)

private theorem ec81416_4995_1_2812 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_72 ec81416_4995_1_512 :=
  fun (i : Nat) ↦ ec81416_4995_1_2405 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)

private theorem ec81416_4995_1_2821 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2273 i)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2256 i) (ec81416_4995_1_2273 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2256 i) (ec81416_4995_1_2242 i) (ec81416_4995_1_2273 i) (ec81416_4995_1_2729 i) (ec81416_4995_1_2243 i))

private theorem ec81416_4995_1_2822 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_133 (ec81416_4995_1_2386 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2625 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i)

private theorem ec81416_4995_1_2860 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) ec81416_4995_1_186 (ec81416_4995_1_2546 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2644 i ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i) (ec81416_4995_1_2640 i)

private theorem ec81416_4995_1_2870 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_237 (ec81416_4995_1_2452 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)

private theorem ec81416_4995_1_2873 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) k (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2423 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2807 i k)

private theorem ec81416_4995_1_2897 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_357 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2415 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4995_1_2812 i)

private theorem ec81416_4995_1_2923 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k) ec81416_4995_1_12 (ec81416_4995_1_2359 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2530 c i k ec81416_4995_1_12 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2359 c i k) (ec81416_4995_1_2800 c i k)

private theorem ec81416_4995_1_2924 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) (ec81416_4995_1_2223 c k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 ec81416_4995_1_12) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2526 c i k ec81416_4995_1_12 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2359 c i k) (ec81416_4995_1_2800 c i k)

private theorem ec81416_4995_1_2929 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) ec81416_4995_1_21 ec81416_4995_1_496 :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2592 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k)

private theorem ec81416_4995_1_2933 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_180 (ec81416_4995_1_2655 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i)

private theorem ec81416_4995_1_2954 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_58 ec81416_4995_1_457 :=
  fun (i : Nat) ↦ ec81416_4995_1_2625 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i)

private theorem ec81416_4995_1_2960 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_42 (ec81416_4995_1_2438 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2606 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)

private theorem ec81416_4995_1_2971 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2265 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2293 i (ec81416_4995_1_2265 i) (ec81416_4995_1_2756 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_4995_1_2245 i) (ec81416_4995_1_2237 i) (ec81416_4995_1_2262 i) (ec81416_4995_1_2728 D c i genericMarker))

private theorem ec81416_4995_1_2974 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_99 (ec81416_4995_1_2388 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i)

private theorem ec81416_4995_1_2979 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) ec81416_4995_1_137 (ec81416_4995_1_2474 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2644 i ec81416_4995_1_137 ec81416_4995_1_273 (ec81416_4995_1_2474 i) (ec81416_4995_1_2860 i)

private theorem ec81416_4995_1_3001 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2316 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 (nat_lit 1)) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2544 c i k (nat_lit 1) (ec81416_4995_1_2316 c i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2923 c i k)

private theorem ec81416_4995_1_3042 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ (ec81416_4995_1_2305 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2242 i) (ec81416_4995_1_2256 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) ((ec81416_4995_1_2284 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2237 i) (ec81416_4995_1_2728 D c i genericMarker) (ec81416_4995_1_2262 i))) (ec81416_4995_1_2407 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2256 i) (ec81416_4995_1_2242 i) (ec81416_4995_1_2729 i)))

private theorem ec81416_4995_1_3048 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_11 ec81416_4995_1_476 :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i)

private theorem ec81416_4995_1_3049 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_149 (ec81416_4995_1_2470 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i)

private theorem ec81416_4995_1_3065 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) ec81416_4995_1_24 (ec81416_4995_1_2402 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2644 i ec81416_4995_1_24 ec81416_4995_1_153 (ec81416_4995_1_2402 i) (ec81416_4995_1_2979 i)

private theorem ec81416_4995_1_3066 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_371 ec81416_4995_1_24) :=
  fun (i : Nat) ↦ ec81416_4995_1_2643 i ec81416_4995_1_24 ec81416_4995_1_153 (ec81416_4995_1_2402 i) (ec81416_4995_1_2979 i)

private theorem ec81416_4995_1_3091 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_256 (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (Nat.add ec81416_4995_1_872 ec81416_4995_1_908) ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (Nat.mul (nat_lit 2097152) ec81416_4995_1_305) (ec81416_4995_1_247 ec81416_4995_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2222 D c) ec81416_4995_1_153 ec81416_4995_1_305 (nat_lit 2097152) (ec81416_4995_1_2216 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2220 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2222 D c) ec81416_4995_1_872 ec81416_4995_1_908 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2222 D c) ec81416_4995_1_808 Bool.false (nat_lit 1048575) (ec81416_4995_1_2234 D c ec81416_4995_1_270 ec81416_4995_1_741 ec81416_4995_1_409 ec81416_4995_1_488 (ec81416_4995_1_2225 D c ec81416_4995_1_153 ec81416_4995_1_351 (nat_lit 2) (ec81416_4995_1_2220 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_4995_1_741 ec81416_4995_1_270 ec81416_4995_1_969))) (ec81416_4995_1_2234 D c ec81416_4995_1_777 (ec81416_4995_1_2230 D c) ec81416_4995_1_543 ec81416_4995_1_534 (ec81416_4995_1_2225 D c ec81416_4995_1_741 ec81416_4995_1_414 (nat_lit 1048576) (ec81416_4995_1_2220 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (ec81416_4995_1_2219 D c)))) (ec81416_4995_1_2755 D c i genericMarker)

private theorem ec81416_4995_1_3104 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_325 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2646 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i)

private theorem ec81416_4995_1_3112 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1246 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)

private theorem ec81416_4995_1_3114 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)

private theorem ec81416_4995_1_3116 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)

private theorem ec81416_4995_1_3117 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2535301200161310898501254644004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2535301200161310898501254644004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2535301200161310898501254644004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1246 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)

private theorem ec81416_4995_1_3122 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3127 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3128 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3129 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3130 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3133 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3136 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3138 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3140 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3141 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_3118 D c i k)

private theorem ec81416_4995_1_3142 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_376 ec81416_4995_1_29) :=
  fun (i : Nat) ↦ ec81416_4995_1_2704 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3143 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_29 (ec81416_4995_1_2400 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3149 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) (Nat.add ec81416_4995_1_760 ec81416_4995_1_533) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2429 i k) (ec81416_4995_1_2268 i k) (ec81416_4995_1_2259 i k) ec81416_4995_1_760 ec81416_4995_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2429 i k) k (ec81416_4995_1_2245 i) ec81416_4995_1_338 ec81416_4995_1_436 (ec81416_4995_1_2434 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2807 i k)) (ec81416_4995_1_2434 i k ec81416_4995_1_12 (ec81416_4995_1_2245 i) (ec81416_4995_1_2246 k) (ec81416_4995_1_2734 i k))) (ec81416_4995_1_2423 i k ec81416_4995_1_105 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k) (ec81416_4995_1_2421 i k)) (ec81416_4995_1_2250 i k)

private theorem ec81416_4995_1_3161 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) (Nat.add ec81416_4995_1_869 ec81416_4995_1_353) Bool.false :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2529 c i k) (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_869 ec81416_4995_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2529 c i k) (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_436 ec81416_4995_1_588 (ec81416_4995_1_2544 c i k ec81416_4995_1_12 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2359 c i k) (ec81416_4995_1_2800 c i k)) (ec81416_4995_1_2544 c i k ec81416_4995_1_105 (ec81416_4995_1_2253 i) (ec81416_4995_1_2440 c i k) (ec81416_4995_1_2528 c i k))) (ec81416_4995_1_2526 c i k (nat_lit 1) (ec81416_4995_1_2316 c i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2923 c i k)) (ec81416_4995_1_2318 c i k)

private theorem ec81416_4995_1_3182 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)) (ec81416_4995_1_2302 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1246 ec81416_4995_1_1198) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3117 D c i k ec81416_4995_1_1198 (ec81416_4995_1_2302 i) (ec81416_4995_1_3088 D c i k) (ec81416_4995_1_3116 D c i k)

private theorem ec81416_4995_1_3184 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_1198 (ec81416_4995_1_3088 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_1198 (ec81416_4995_1_2302 i) (ec81416_4995_1_3088 D c i k) (ec81416_4995_1_3116 D c i k)

private theorem ec81416_4995_1_3199 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2281 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_204 (ec81416_4995_1_2448 i) (Nat.add ec81416_4995_1_492 ec81416_4995_1_740) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (nat_lit 0) ec81416_4995_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2457 i)) (ec81416_4995_1_2456 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2457 i) ec81416_4995_1_492 ec81416_4995_1_740 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2457 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2265 i) (nat_lit 0) ec81416_4995_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2457 i)) (ec81416_4995_1_2464 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (ec81416_4995_1_2971 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2457 i) (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_339 ec81416_4995_1_329 (ec81416_4995_1_2456 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2457 i) (ec81416_4995_1_2279 i) ec81416_4995_1_195 (nat_lit 2) (ec81416_4995_1_2464 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i))) (ec81416_4995_1_2629 i)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2393 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2821 i))

private theorem ec81416_4995_1_3219 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2316 c i k) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_337 (ec81416_4995_1_2518 c i k) (ec81416_4995_1_618 ec81416_4995_1_1350) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2316 c i k) (nat_lit 0) ec81416_4995_1_338 (ec81416_4995_1_2566 c i k) (ec81416_4995_1_3001 c i k) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2573 c i k ec81416_4995_1_599 ec81416_4995_1_1350 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2529 c i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2223 c k) (nat_lit 0) ec81416_4995_1_432 (ec81416_4995_1_2560 c i k) (ec81416_4995_1_2924 c i k) (ec81416_4995_1_2355 c hc k a)) (ec81416_4995_1_2573 c i k ec81416_4995_1_624 ec81416_4995_1_1088 Bool.false Bool.false (ec81416_4995_1_2554 c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2253 i) (nat_lit 0) ec81416_4995_1_533 (ec81416_4995_1_2560 c i k) (ec81416_4995_1_2794 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) (ec81416_4995_1_2394 i) (ec81416_4995_1_2455 i))) (ec81416_4995_1_3161 c i k)))

private theorem ec81416_4995_1_3226 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_1182 (ec81416_4995_1_3085 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_1182 (ec81416_4995_1_2307 i) (ec81416_4995_1_3085 D c i k) (ec81416_4995_1_3184 D c i k)

private theorem ec81416_4995_1_3227 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2307 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1246 ec81416_4995_1_1182) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3112 D c i k ec81416_4995_1_1182 (ec81416_4995_1_2307 i) (ec81416_4995_1_3085 D c i k) (ec81416_4995_1_3184 D c i k)

private theorem ec81416_4995_1_3243 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2253 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2316 c i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_172 (ec81416_4995_1_2253 i) (ec81416_4995_1_2316 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) (ec81416_4995_1_3042 D c i genericMarker) (ec81416_4995_1_2455 i)) (ec81416_4995_1_312 (ec81416_4995_1_2518 c i k) (Nat.add ec81416_4995_1_1088 ec81416_4995_1_596) (ec81416_4995_1_2253 i) (ec81416_4995_1_2316 c i k) ec81416_4995_1_533 ec81416_4995_1_338 (ec81416_4995_1_2794 c i k) (ec81416_4995_1_3001 c i k) (nat_lit 0) ((by decide +kernel)) Bool.false (ec81416_4995_1_2573 c i k ec81416_4995_1_1088 ec81416_4995_1_596 Bool.false Bool.false (ec81416_4995_1_3161 c i k) (ec81416_4995_1_2554 c i k (ec81416_4995_1_2244 c k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_432 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2529 c i k) (ec81416_4995_1_2223 c k) ec81416_4995_1_432 (ec81416_4995_1_2924 c i k)) (ec81416_4995_1_2566 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4) ec81416_4995_1_85 (ec81416_4995_1_2292 c k) (Nat.add (nat_lit 0) ec81416_4995_1_111) (ec81416_4995_1_2244 c k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_85 (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec81416_4995_1_85 (ec81416_4995_1_2292 c k) (nat_lit 1) (ec81416_4995_1_2223 c k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec81416_4995_1_2354 c k)) (ec81416_4995_1_2364 c k) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2338 c k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2223 c k) (nat_lit 0) ec81416_4995_1_111 (ec81416_4995_1_2364 c k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec81416_4995_1_85 (ec81416_4995_1_2292 c k) (nat_lit 1) (ec81416_4995_1_2223 c k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec81416_4995_1_2354 c k)) (ec81416_4995_1_2355 c hc k a))))))

private theorem ec81416_4995_1_3249 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_204 (ec81416_4995_1_2480 i) (Nat.add ec81416_4995_1_358 ec81416_4995_1_749) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) (nat_lit 0) ec81416_4995_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2493 i)) (ec81416_4995_1_2488 i ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2493 i) ec81416_4995_1_358 ec81416_4995_1_749 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2493 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2281 i) (nat_lit 0) ec81416_4995_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2493 i)) (ec81416_4995_1_2491 i (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2763 i)) (ec81416_4995_1_3199 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2493 i) (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_229 ec81416_4995_1_483 (ec81416_4995_1_2488 i (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2763 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2493 i) (ec81416_4995_1_2302 i) ec81416_4995_1_322 (nat_lit 2) (ec81416_4995_1_2491 i ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i))) (ec81416_4995_1_2651 i)))

private theorem ec81416_4995_1_3262 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_1139 (ec81416_4995_1_3068 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_1139 (ec81416_4995_1_2278 i) (ec81416_4995_1_3068 D c i k) (ec81416_4995_1_3226 D c i k)

private theorem ec81416_4995_1_3277 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_1117 (ec81416_4995_1_3051 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_1117 (ec81416_4995_1_2235 k) (ec81416_4995_1_3051 D c i k) (ec81416_4995_1_3262 D c i k)

private theorem ec81416_4995_1_3293 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_1091 (ec81416_4995_1_3043 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_1091 (ec81416_4995_1_50 c) (ec81416_4995_1_3043 D c i k) (ec81416_4995_1_3277 D c i k)

private theorem ec81416_4995_1_3307 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_1031 (ec81416_4995_1_3038 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_1031 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3038 D c i k) (ec81416_4995_1_3293 D c i k)

private theorem ec81416_4995_1_3317 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_987 (ec81416_4995_1_3016 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_987 (ec81416_4995_1_2252 k) (ec81416_4995_1_3016 D c i k) (ec81416_4995_1_3307 D c i k)

private theorem ec81416_4995_1_3327 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_943 (ec81416_4995_1_3008 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_943 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_3008 D c i k) (ec81416_4995_1_3317 D c i k)

private theorem ec81416_4995_1_3335 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_889 (ec81416_4995_1_2975 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_889 (ec81416_4995_1_2277 i) (ec81416_4995_1_2975 D c i k) (ec81416_4995_1_3327 D c i k)

private theorem ec81416_4995_1_3346 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_850 (ec81416_4995_1_2967 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_850 (ec81416_4995_1_2253 i) (ec81416_4995_1_2967 D c i k) (ec81416_4995_1_3335 D c i k)

private theorem ec81416_4995_1_3353 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_798 (ec81416_4995_1_2959 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_798 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2959 D c i k) (ec81416_4995_1_3346 D c i k)

private theorem ec81416_4995_1_3360 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (Nat.add ec81416_4995_1_551 ec81416_4995_1_1408) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) (nat_lit 0) (ec81416_4995_1_283 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2601 i k)) (ec81416_4995_1_2615 i k (nat_lit 1) (ec81416_4995_1_2353 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_4995_1_2960 i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2626 i k ec81416_4995_1_551 ec81416_4995_1_1408 Bool.false Bool.true (ec81416_4995_1_2633 i k ec81416_4995_1_273 (nat_lit 0) ec81416_4995_1_514 (ec81416_4995_1_2630 i k) (ec81416_4995_1_2616 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)) ec81416_4995_1_524) (ec81416_4995_1_2626 i k ec81416_4995_1_717 ec81416_4995_1_1119 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2601 i k) ec81416_4995_1_648 Bool.false (nat_lit 63) (ec81416_4995_1_2633 i k ec81416_4995_1_763 (nat_lit 0) ec81416_4995_1_601 (ec81416_4995_1_2630 i k) (ec81416_4995_1_2616 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)) ec81416_4995_1_2206)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2601 i k) ec81416_4995_1_1008 (ec81416_4995_1_2353 i k) ec81416_4995_1_910 ec81416_4995_1_382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2601 i k) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_478 ec81416_4995_1_635 (ec81416_4995_1_2615 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2601 i k) ec81416_4995_1_763 ec81416_4995_1_553 (nat_lit 64) (ec81416_4995_1_2615 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)))) (ec81416_4995_1_2616 i k (nat_lit 1) (ec81416_4995_1_2353 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_4995_1_2960 i k)) (ec81416_4995_1_92 (nat_lit 64) (nat_lit 0) ec81416_4995_1_153 (ec81416_4995_1_2321 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) (Nat.add ec81416_4995_1_733 ec81416_4995_1_531) ec81416_4995_1_261 (ec81416_4995_1_2321 i k) (Nat.mul (nat_lit 18446744073709551616) ec81416_4995_1_227) (ec81416_4995_1_168 ec81416_4995_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2424 i k) ec81416_4995_1_153 ec81416_4995_1_227 (nat_lit 18446744073709551616) (ec81416_4995_1_2775 i k)) (ec81416_4995_1_2439 i k ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2424 i k) ec81416_4995_1_733 ec81416_4995_1_531 Bool.true Bool.true (ec81416_4995_1_2441 i k ec81416_4995_1_262 (ec81416_4995_1_2321 i k) ec81416_4995_1_372 ec81416_4995_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2424 i k) ec81416_4995_1_153 ec81416_4995_1_230 (nat_lit 368934881474191032320) (ec81416_4995_1_2439 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284)) (ec81416_4995_1_2725 i k))) (ec81416_4995_1_2419 i k ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (Nat.add ec81416_4995_1_871 ec81416_4995_1_887) ec81416_4995_1_262 (ec81416_4995_1_2321 i k) (Nat.mul (nat_lit 368934881474191032320) ec81416_4995_1_391) (ec81416_4995_1_279 ec81416_4995_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2597 i k) ec81416_4995_1_153 ec81416_4995_1_391 (nat_lit 368934881474191032320) (ec81416_4995_1_2591 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec81416_4995_1_2929 i k))) (ec81416_4995_1_2588 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2597 i k) ec81416_4995_1_871 ec81416_4995_1_887 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2597 i k) ec81416_4995_1_801 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2597 i k) ec81416_4995_1_261 (ec81416_4995_1_2276 i k) ec81416_4995_1_443 ec81416_4995_1_523 (ec81416_4995_1_2612 i k ec81416_4995_1_153 ec81416_4995_1_306 (nat_lit 18446744073709551616) (ec81416_4995_1_2588 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec81416_4995_1_2929 i k))) (ec81416_4995_1_2591 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4995_1_261 (ec81416_4995_1_2272 i) (ec81416_4995_1_2276 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2272 i) ec81416_4995_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2272 i) ec81416_4995_1_261) (ec81416_4995_1_2299 i) ec81416_4995_1_1008 (ec81416_4995_1_159 (ec81416_4995_1_2272 i) ec81416_4995_1_153 (ec81416_4995_1_2756 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (Nat.add ec81416_4995_1_1380 ec81416_4995_1_1354) ec81416_4995_1_1008 (ec81416_4995_1_2299 i) (Nat.add ec81416_4995_1_578 ec81416_4995_1_705) (ec81416_4995_1_393 ec81416_4995_1_242) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2417 i) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_578 ec81416_4995_1_705 (ec81416_4995_1_2415 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)) (ec81416_4995_1_2432 i ec81416_4995_1_763 ec81416_4995_1_627 (nat_lit 64) (ec81416_4995_1_2415 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i)))) (ec81416_4995_1_2404 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)) (nat_lit 9) ((by decide +kernel)) (ec81416_4995_1_2428 i ec81416_4995_1_1380 ec81416_4995_1_1354 Bool.true Bool.true (ec81416_4995_1_2428 i ec81416_4995_1_720 ec81416_4995_1_1052 Bool.false Bool.true (ec81416_4995_1_2436 i ec81416_4995_1_656 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2417 i) ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_580 (nat_lit 0) (ec81416_4995_1_2404 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2417 i)) ec81416_4995_1_529)) (ec81416_4995_1_2436 i ec81416_4995_1_974 Bool.true (nat_lit 63) (ec81416_4995_1_2435 i ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_697 ec81416_4995_1_560 (ec81416_4995_1_2427 i ec81416_4995_1_763 ec81416_4995_1_621 (nat_lit 10) (ec81416_4995_1_2404 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i))) (ec81416_4995_1_2432 i ec81416_4995_1_153 ec81416_4995_1_415 (nat_lit 7) (ec81416_4995_1_2897 i)) ec81416_4995_1_2203))) (ec81416_4995_1_2428 i ec81416_4995_1_1048 ec81416_4995_1_671 Bool.true Bool.true (ec81416_4995_1_2436 i ec81416_4995_1_1005 Bool.true (nat_lit 9) (ec81416_4995_1_2435 i ec81416_4995_1_256 (ec81416_4995_1_2299 i) ec81416_4995_1_614 ec81416_4995_1_694 (ec81416_4995_1_2427 i ec81416_4995_1_153 ec81416_4995_1_511 (nat_lit 2097152) (ec81416_4995_1_2404 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4995_1_2812 i))) (ec81416_4995_1_2415 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)) (ec81416_4995_1_3091 D c i genericMarker))) (ec81416_4995_1_2436 i ec81416_4995_1_613 Bool.true (nat_lit 20971071) (ec81416_4995_1_2435 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2417 i)) (ec81416_4995_1_2897 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))) (ec81416_4995_1_2257 i (ec81416_4995_1_2259 i k) (ec81416_4995_1_2728 D c i genericMarker) (ec81416_4995_1_312 (ec81416_4995_1_2409 i k) (Nat.add ec81416_4995_1_1079 ec81416_4995_1_516) (ec81416_4995_1_2245 i) (ec81416_4995_1_2259 i k) ec81416_4995_1_432 ec81416_4995_1_588 (ec81416_4995_1_2806 i k) (ec81416_4995_1_2740 i k) (nat_lit 0) ((by decide +kernel)) Bool.false (ec81416_4995_1_2450 i k ec81416_4995_1_1079 ec81416_4995_1_516 Bool.false Bool.false (ec81416_4995_1_3149 i k) (ec81416_4995_1_2445 i k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_353 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2429 i k) k ec81416_4995_1_353 (ec81416_4995_1_2873 i k)) (ec81416_4995_1_2444 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) (Nat.add ec81416_4995_1_712 ec81416_4995_1_315) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_151 ec81416_4995_1_52) (nat_lit 0) (ec81416_4995_1_2289 k ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)) (ec81416_4995_1_2315 k) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2303 k) ec81416_4995_1_712 ec81416_4995_1_315 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2303 k) ec81416_4995_1_153 k ec81416_4995_1_197 ec81416_4995_1_355 (ec81416_4995_1_2289 k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec81416_4995_1_2478 k)) (ec81416_4995_1_2296 k ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)) a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2303 k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_215 (ec81416_4995_1_2315 k) (ec81416_4995_1_2296 k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec81416_4995_1_2478 k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2597 i k) (ec81416_4995_1_2320 i k) (ec81416_4995_1_2321 i k) ec81416_4995_1_604 ec81416_4995_1_545 (ec81416_4995_1_2612 i k (ec81416_4995_1_2276 i k) ec81416_4995_1_454 (nat_lit 20) (ec81416_4995_1_2588 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k))) (ec81416_4995_1_2591 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)) (ec81416_4995_1_2376 i k))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2424 i k) ec81416_4995_1_303 Bool.true (nat_lit 350488137400481480703) (ec81416_4995_1_2441 i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2424 i k)) (ec81416_4995_1_2775 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

private theorem ec81416_4995_1_3363 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_780 (ec81416_4995_1_2910 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_780 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2910 D c i k) (ec81416_4995_1_3353 D c i k)

private theorem ec81416_4995_1_3368 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_722 (ec81416_4995_1_2866 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_722 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2866 D c i k) (ec81416_4995_1_3363 D c i k)

private theorem ec81416_4995_1_3375 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_684 (ec81416_4995_1_2816 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_684 (ec81416_4995_1_2272 i) (ec81416_4995_1_2816 D c i k) (ec81416_4995_1_3368 D c i k)

private theorem ec81416_4995_1_3378 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_630 (ec81416_4995_1_2801 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_630 (ec81416_4995_1_2265 i) (ec81416_4995_1_2801 D c i k) (ec81416_4995_1_3375 D c i k)

private theorem ec81416_4995_1_3381 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_557 (ec81416_4995_1_2762 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_557 (ec81416_4995_1_2279 i) (ec81416_4995_1_2762 D c i k) (ec81416_4995_1_3378 D c i k)

private theorem ec81416_4995_1_3385 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_458 (ec81416_4995_1_2736 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_458 (ec81416_4995_1_2297 i) (ec81416_4995_1_2736 D c i k) (ec81416_4995_1_3381 D c i k)

private theorem ec81416_4995_1_3389 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_375 (ec81416_4995_1_2713 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_375 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2713 D c i k) (ec81416_4995_1_3385 D c i k)

private theorem ec81416_4995_1_3391 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)) (ec81416_4995_1_2399 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1246 ec81416_4995_1_240) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3117 D c i k ec81416_4995_1_240 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2536 c i k) (ec81416_4995_1_3389 D c i k)

private theorem ec81416_4995_1_3393 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_240 (ec81416_4995_1_2536 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_240 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2536 c i k) (ec81416_4995_1_3389 D c i k)

private theorem ec81416_4995_1_3396 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_135 (ec81416_4995_1_2340 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_135 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2340 i) (ec81416_4995_1_3393 D c i k)

private theorem ec81416_4995_1_3399 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_255 (ec81416_4995_1_2366 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (Nat.add ec81416_4995_1_1097 ec81416_4995_1_1700) ec81416_4995_1_255 (ec81416_4995_1_2366 i) (Nat.mul (nat_lit 10485753) ec81416_4995_1_572) (Nat.mul (nat_lit 5) ec81416_4995_1_462) (ec81416_4995_1_2716 i (nat_lit 10485753) (ec81416_4995_1_3142 i)) (ec81416_4995_1_2706 i (ec81416_4995_1_2335 i) ec81416_4995_1_462 (nat_lit 5) (ec81416_4995_1_2700 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i))) (nat_lit 19) ((by decide +kernel)) (ec81416_4995_1_2709 i ec81416_4995_1_1097 ec81416_4995_1_1700 Bool.true Bool.true (ec81416_4995_1_2708 i ec81416_4995_1_1026 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_281 (ec81416_4995_1_2337 i) ec81416_4995_1_664 ec81416_4995_1_699 (ec81416_4995_1_2706 i ec81416_4995_1_153 ec81416_4995_1_595 (nat_lit 20971513) (ec81416_4995_1_2700 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i))) (ec81416_4995_1_2707 i (ec81416_4995_1_2314 i) ec81416_4995_1_663 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (Nat.add ec81416_4995_1_845 ec81416_4995_1_914) ec81416_4995_1_281 (ec81416_4995_1_2337 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_373) (Nat.mul (nat_lit 10) ec81416_4995_1_609) (ec81416_4995_1_2639 i ec81416_4995_1_153 ec81416_4995_1_373 (nat_lit 20971513) (ec81416_4995_1_2618 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2635 i (ec81416_4995_1_2314 i) ec81416_4995_1_609 (nat_lit 10) (ec81416_4995_1_2631 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2621 i) ec81416_4995_1_845 ec81416_4995_1_914 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2621 i) ec81416_4995_1_281 (ec81416_4995_1_2339 i) ec81416_4995_1_463 ec81416_4995_1_550 (ec81416_4995_1_2635 i ec81416_4995_1_153 ec81416_4995_1_323 (nat_lit 20971513) (ec81416_4995_1_2631 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2639 i (ec81416_4995_1_2311 i) ec81416_4995_1_425 (nat_lit 10) (ec81416_4995_1_2618 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (Nat.add ec81416_4995_1_1053 ec81416_4995_1_1665) ec81416_4995_1_281 (ec81416_4995_1_2339 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_445) (Nat.mul (nat_lit 10) ec81416_4995_1_600) (ec81416_4995_1_2673 i (nat_lit 20971513) (ec81416_4995_1_3104 i)) (ec81416_4995_1_2662 i (ec81416_4995_1_2311 i) ec81416_4995_1_600 (nat_lit 10) (ec81416_4995_1_2652 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2667 i ec81416_4995_1_1053 ec81416_4995_1_1665 Bool.true Bool.true (ec81416_4995_1_2665 i ec81416_4995_1_970 Bool.true (nat_lit 9) (ec81416_4995_1_2666 i ec81416_4995_1_256 (ec81416_4995_1_2295 i) ec81416_4995_1_586 ec81416_4995_1_711 (ec81416_4995_1_2662 i ec81416_4995_1_153 ec81416_4995_1_449 (nat_lit 2097152) (ec81416_4995_1_2652 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i))) (ec81416_4995_1_2646 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4995_1_256 (ec81416_4995_1_2299 i) (ec81416_4995_1_2295 i) (ec81416_4995_1_3091 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2295 i) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) (ec81416_4995_1_2789 D c i genericMarker)))))) (ec81416_4995_1_2667 i ec81416_4995_1_968 ec81416_4995_1_1332 Bool.true Bool.false (ec81416_4995_1_2666 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_594 ec81416_4995_1_708 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2656 i) ec81416_4995_1_288 ec81416_4995_1_594 (ec81416_4995_1_2673 i (nat_lit 7) (ec81416_4995_1_3104 i))) (ec81416_4995_1_2664 i ec81416_4995_1_90 ec81416_4995_1_662 (nat_lit 10) (ec81416_4995_1_2646 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) ec81416_4995_1_2215) (ec81416_4995_1_2665 i ec81416_4995_1_1291 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2295 i) ec81416_4995_1_90) (ec81416_4995_1_2311 i) ec81416_4995_1_1035 ec81416_4995_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2656 i) (ec81416_4995_1_2295 i) ec81416_4995_1_90 ec81416_4995_1_701 ec81416_4995_1_660 (ec81416_4995_1_2652 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (ec81416_4995_1_2652 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) (ec81416_4995_1_2646 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2344 i) ((by decide +kernel))).1 (ec81416_4995_1_2971 D c i genericMarker)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2621 i) ec81416_4995_1_854 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2621 i) (ec81416_4995_1_2311 i) (ec81416_4995_1_2314 i) ec81416_4995_1_420 ec81416_4995_1_606 (ec81416_4995_1_2631 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i)) (ec81416_4995_1_2618 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2281 i) (ec81416_4995_1_2279 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2821 i) (ec81416_4995_1_2393 i))))))))) (ec81416_4995_1_2709 i ec81416_4995_1_1137 ec81416_4995_1_1299 Bool.true Bool.false (ec81416_4995_1_2708 i ec81416_4995_1_1058 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_632 ec81416_4995_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2693 i) ec81416_4995_1_288 ec81416_4995_1_632 (ec81416_4995_1_2716 i (nat_lit 7) (ec81416_4995_1_3142 i))) (ec81416_4995_1_2707 i ec81416_4995_1_90 ec81416_4995_1_678 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) ec81416_4995_1_2215)) (ec81416_4995_1_2708 i ec81416_4995_1_1252 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2314 i) ec81416_4995_1_90) (ec81416_4995_1_2335 i) ec81416_4995_1_1025 ec81416_4995_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2693 i) (ec81416_4995_1_2314 i) ec81416_4995_1_90 ec81416_4995_1_650 ec81416_4995_1_681 (ec81416_4995_1_2700 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i)) (ec81416_4995_1_2700 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) (ec81416_4995_1_2704 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2302 i) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2372 i) ((by decide +kernel))).1 (ec81416_4995_1_3199 D c i genericMarker))))))

private theorem ec81416_4995_1_3400 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) ec81416_4995_1_16 ec81416_4995_1_412 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3114 D c i k ec81416_4995_1_16 (ec81416_4995_1_2281 i) ec81416_4995_1_412 (ec81416_4995_1_3396 D c i k)

private theorem ec81416_4995_1_3403 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1246 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3117 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200161310898501254644004)) (ec81416_4995_1_3400 D c i k)

private theorem ec81416_4995_1_3405 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_153) (Nat.mul (nat_lit 1048576) ec81416_4995_1_1280) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3138 D c i k ec81416_4995_1_153 ec81416_4995_1_1280 (nat_lit 1048576) (ec81416_4995_1_3403 D c i k)

private theorem ec81416_4995_1_3417 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2451 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1495 ec81416_4995_1_1517) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3128 D c i k (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2451 D i k) ec81416_4995_1_1495 ec81416_4995_1_1517 (ec81416_4995_1_3112 D c i k ec81416_4995_1_722 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2866 D c i k) (ec81416_4995_1_3363 D c i k)) (ec81416_4995_1_3117 D c i k ec81416_4995_1_780 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2910 D c i k) (ec81416_4995_1_3353 D c i k))

private theorem ec81416_4995_1_3424 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1601 ec81416_4995_1_1491) Bool.false :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3122 D c i k (ec81416_4995_1_2277 i) (ec81416_4995_1_2351 c i k) ec81416_4995_1_1601 ec81416_4995_1_1491 (ec81416_4995_1_3112 D c i k ec81416_4995_1_889 (ec81416_4995_1_2277 i) (ec81416_4995_1_2975 D c i k) (ec81416_4995_1_3327 D c i k)) (ec81416_4995_1_3117 D c i k ec81416_4995_1_722 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2866 D c i k) (ec81416_4995_1_3363 D c i k)) (ec81416_4995_1_3243 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3429 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2302 i) ec81416_4995_1_261 → False :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2302 i) ec81416_4995_1_261) (ec81416_4995_1_2335 i) ec81416_4995_1_1008 (ec81416_4995_1_159 (ec81416_4995_1_2302 i) ec81416_4995_1_153 (ec81416_4995_1_3249 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) (Nat.add ec81416_4995_1_1444 ec81416_4995_1_1352) ec81416_4995_1_1008 (ec81416_4995_1_2335 i) (Nat.add ec81416_4995_1_644 ec81416_4995_1_721) (ec81416_4995_1_408 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2645 i) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_644 ec81416_4995_1_721 (ec81416_4995_1_2643 i ec81416_4995_1_137 ec81416_4995_1_273 (ec81416_4995_1_2474 i) (ec81416_4995_1_2860 i)) (ec81416_4995_1_2659 i ec81416_4995_1_763 ec81416_4995_1_707 (nat_lit 64) (ec81416_4995_1_2643 i ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i) (ec81416_4995_1_2640 i)))) (ec81416_4995_1_2641 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419443320)) (ec81416_4995_1_3065 i)) (nat_lit 49) ((by decide +kernel)) (ec81416_4995_1_2660 i ec81416_4995_1_1444 ec81416_4995_1_1352 Bool.true Bool.true (ec81416_4995_1_2660 i ec81416_4995_1_753 ec81416_4995_1_1133 Bool.false Bool.true (ec81416_4995_1_2654 i ec81416_4995_1_693 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2645 i) ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_623 (nat_lit 0) (ec81416_4995_1_2641 i ec81416_4995_1_137 ec81416_4995_1_273 (ec81416_4995_1_2474 i) (ec81416_4995_1_2860 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2645 i)) ec81416_4995_1_529)) (ec81416_4995_1_2654 i ec81416_4995_1_1069 Bool.true (nat_lit 319) (ec81416_4995_1_2649 i ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_723 ec81416_4995_1_647 (ec81416_4995_1_2648 i ec81416_4995_1_763 ec81416_4995_1_680 (nat_lit 10) (ec81416_4995_1_2641 i ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i) (ec81416_4995_1_2640 i))) (ec81416_4995_1_2659 i ec81416_4995_1_153 ec81416_4995_1_532 (nat_lit 7) (ec81416_4995_1_3066 i)) ec81416_4995_1_2203))) (ec81416_4995_1_2660 i ec81416_4995_1_1009 ec81416_4995_1_718 Bool.true Bool.true (ec81416_4995_1_2654 i ec81416_4995_1_950 Bool.true (nat_lit 9) (ec81416_4995_1_2649 i ec81416_4995_1_255 (ec81416_4995_1_2366 i) ec81416_4995_1_669 ec81416_4995_1_556 (ec81416_4995_1_2648 i ec81416_4995_1_153 ec81416_4995_1_592 (nat_lit 10485753) (ec81416_4995_1_2641 i ec81416_4995_1_24 ec81416_4995_1_153 (ec81416_4995_1_2402 i) (ec81416_4995_1_2979 i))) (ec81416_4995_1_2659 i (ec81416_4995_1_2335 i) ec81416_4995_1_495 (nat_lit 5) (ec81416_4995_1_2643 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419443320)) (ec81416_4995_1_3065 i))) (ec81416_4995_1_3399 D c i genericMarker))) (ec81416_4995_1_2654 i ec81416_4995_1_634 Bool.true (nat_lit 104855289) (ec81416_4995_1_2649 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2645 i)) (ec81416_4995_1_3066 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

private theorem ec81416_4995_1_3430 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_261 (ec81416_4995_1_2302 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2302 i) ec81416_4995_1_261 (ec81416_4995_1_3429 D c i genericMarker)

private theorem ec81416_4995_1_3432 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ (nat_lit 34358689791)) ec81416_4995_1_1929) Bool.false :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3140 D c i k ec81416_4995_1_1929 Bool.false (nat_lit 34358689791) (ec81416_4995_1_3424 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3443 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2349 i) (ec81416_4995_1_2319 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1722 ec81416_4995_1_1912) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3128 D c i k (ec81416_4995_1_2349 i) (ec81416_4995_1_2319 i) ec81416_4995_1_1722 ec81416_4995_1_1912 (ec81416_4995_1_3136 D c i k (ec81416_4995_1_2307 i) ec81416_4995_1_1703 (nat_lit 65536) (ec81416_4995_1_3227 D c i k)) (ec81416_4995_1_3141 D c i k (ec81416_4995_1_2278 i) ec81416_4995_1_292 ec81416_4995_1_1692 ec81416_4995_1_1301 (ec81416_4995_1_3117 D c i k ec81416_4995_1_1139 (ec81416_4995_1_2278 i) (ec81416_4995_1_3068 D c i k) (ec81416_4995_1_3226 D c i k)) (ec81416_4995_1_3405 D c i k))

private theorem ec81416_4995_1_3448 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1722 ec81416_4995_1_1912) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3443 D c i k (ec81416_4995_1_2563 i)

private theorem ec81416_4995_1_3455 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (Nat.add (Nat.add ec81416_4995_1_2209 ec81416_4995_1_2212) (Nat.mul (Nat.succ n) (Nat.add (ec81416_4995_1_1260 ec81416_4995_1_943) ec81416_4995_1_1280)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)) (Nat.add ec81416_4995_1_2209 ec81416_4995_1_2212) Bool.true → @LT.lt Real Real.instLT ec81416_4995_1_153 (ec81416_4995_1_2329 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k) (Nat.add ec81416_4995_1_2209 ec81416_4995_1_2212) ec81416_4995_1_153 (ec81416_4995_1_2329 D i k) ec81416_4995_1_1280 (ec81416_4995_1_1260 ec81416_4995_1_943) (ec81416_4995_1_3403 D c i k) (ec81416_4995_1_3112 D c i k ec81416_4995_1_943 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_3008 D c i k) (ec81416_4995_1_3317 D c i k))

private theorem ec81416_4995_1_3456 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (Nat.add (Nat.add ec81416_4995_1_2209 ec81416_4995_1_2212) (Nat.mul (Nat.succ (nat_lit 524287)) (Nat.add (ec81416_4995_1_1260 ec81416_4995_1_943) ec81416_4995_1_1280)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)) (Nat.add ec81416_4995_1_2209 ec81416_4995_1_2212) Bool.true → @LT.lt Real Real.instLT ec81416_4995_1_153 (ec81416_4995_1_2329 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3455 D c i k (nat_lit 524287)

private theorem ec81416_4995_1_3457 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2535301200161310898501254644004) ec81416_4995_1_1246 (ec81416_4995_1_3110 D c i k)) (Nat.add ec81416_4995_1_2209 ec81416_4995_1_2212) Bool.true → @LT.lt Real Real.instLT ec81416_4995_1_153 (ec81416_4995_1_2329 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3456 D c i k ((by decide +kernel))

private theorem ec81416_4995_1_3459 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1989 ec81416_4995_1_1992) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_1989 ec81416_4995_1_1992 Bool.false Bool.false (ec81416_4995_1_3140 D c i k ec81416_4995_1_1981 Bool.false (nat_lit 34358689791) (ec81416_4995_1_3133 D c i k (ec81416_4995_1_2307 i) (ec81416_4995_1_2277 i) ec81416_4995_1_1703 ec81416_4995_1_1602 (ec81416_4995_1_3227 D c i k) (ec81416_4995_1_3117 D c i k ec81416_4995_1_889 (ec81416_4995_1_2277 i) (ec81416_4995_1_2975 D c i k) (ec81416_4995_1_3327 D c i k)) (ec81416_4995_1_2477 i))) (ec81416_4995_1_3140 D c i k ec81416_4995_1_1985 Bool.false (nat_lit 524287) (ec81416_4995_1_3127 D c i k (ec81416_4995_1_2252 k) (ec81416_4995_1_2258 k) ec81416_4995_1_1625 ec81416_4995_1_1694 (ec81416_4995_1_3112 D c i k ec81416_4995_1_987 (ec81416_4995_1_2252 k) (ec81416_4995_1_3016 D c i k) (ec81416_4995_1_3307 D c i k)) (ec81416_4995_1_3138 D c i k (ec81416_4995_1_2235 k) ec81416_4995_1_1674 (nat_lit 2) (ec81416_4995_1_3117 D c i k ec81416_4995_1_1117 (ec81416_4995_1_2235 k) (ec81416_4995_1_3051 D c i k) (ec81416_4995_1_3262 D c i k))) (ec81416_4995_1_2304 k)))

private theorem ec81416_4995_1_3462 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2070) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3140 D c i k ec81416_4995_1_2070 Bool.true (nat_lit 15) (ec81416_4995_1_3448 D c i k)

private theorem ec81416_4995_1_3471 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1474 ec81416_4995_1_1459) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3133 D c i k (ec81416_4995_1_2272 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1474 ec81416_4995_1_1459 (ec81416_4995_1_3112 D c i k ec81416_4995_1_684 (ec81416_4995_1_2272 i) (ec81416_4995_1_2816 D c i k) (ec81416_4995_1_3368 D c i k)) (ec81416_4995_1_3117 D c i k ec81416_4995_1_630 (ec81416_4995_1_2265 i) (ec81416_4995_1_2801 D c i k) (ec81416_4995_1_3375 D c i k))

private theorem ec81416_4995_1_3475 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1474 ec81416_4995_1_1459) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3471 D c i k (ec81416_4995_1_2789 D c i genericMarker)

private theorem ec81416_4995_1_3479 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_2090 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1883 ec81416_4995_1_2090) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_1883 ec81416_4995_1_2090 Bool.false Bool.true (ec81416_4995_1_3475 D c i genericMarker k)

private theorem ec81416_4995_1_3489 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1468 ec81416_4995_1_1458) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3133 D c i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_1468 ec81416_4995_1_1458 (ec81416_4995_1_3112 D c i k ec81416_4995_1_630 (ec81416_4995_1_2265 i) (ec81416_4995_1_2801 D c i k) (ec81416_4995_1_3375 D c i k)) (ec81416_4995_1_3138 D c i k (ec81416_4995_1_2279 i) ec81416_4995_1_1436 (nat_lit 2) (ec81416_4995_1_3117 D c i k ec81416_4995_1_557 (ec81416_4995_1_2279 i) (ec81416_4995_1_2762 D c i k) (ec81416_4995_1_3378 D c i k)))

private theorem ec81416_4995_1_3490 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1399 ec81416_4995_1_1481) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3128 D c i k (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) ec81416_4995_1_1399 ec81416_4995_1_1481 (ec81416_4995_1_3112 D c i k ec81416_4995_1_375 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2713 D c i k) (ec81416_4995_1_3385 D c i k)) (ec81416_4995_1_3117 D c i k ec81416_4995_1_684 (ec81416_4995_1_2272 i) (ec81416_4995_1_2816 D c i k) (ec81416_4995_1_3368 D c i k))

private theorem ec81416_4995_1_3492 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1468 ec81416_4995_1_1458) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3489 D c i k (ec81416_4995_1_2629 i)

private theorem ec81416_4995_1_3495 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1399 ec81416_4995_1_1481) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3490 D c i k (ec81416_4995_1_2727 D c i genericMarker)

private theorem ec81416_4995_1_3502 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2223 c k) ec81416_4995_1_292) (Nat.add ec81416_4995_1_1546 ec81416_4995_1_1301) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3141 D c i k (ec81416_4995_1_2223 c k) ec81416_4995_1_292 ec81416_4995_1_1546 ec81416_4995_1_1301 (ec81416_4995_1_3117 D c i k ec81416_4995_1_798 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2959 D c i k) (ec81416_4995_1_3346 D c i k)) (ec81416_4995_1_3405 D c i k)

private theorem ec81416_4995_1_3504 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_1932 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1871 ec81416_4995_1_1932) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_1871 ec81416_4995_1_1932 Bool.false Bool.false (ec81416_4995_1_3492 D c i k)

private theorem ec81416_4995_1_3506 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_1361 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1850 ec81416_4995_1_1361) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_1850 ec81416_4995_1_1361 Bool.true Bool.true (ec81416_4995_1_3495 D c i genericMarker k)

private theorem ec81416_4995_1_3508 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1451 ec81416_4995_1_1414) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3133 D c i k (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1451 ec81416_4995_1_1414 (ec81416_4995_1_3112 D c i k ec81416_4995_1_557 (ec81416_4995_1_2279 i) (ec81416_4995_1_2762 D c i k) (ec81416_4995_1_3378 D c i k)) (ec81416_4995_1_3117 D c i k ec81416_4995_1_458 (ec81416_4995_1_2297 i) (ec81416_4995_1_2736 D c i k) (ec81416_4995_1_3381 D c i k))

private theorem ec81416_4995_1_3512 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1451 ec81416_4995_1_1414) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3508 D c i k (ec81416_4995_1_2393 i)

private theorem ec81416_4995_1_3525 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_1845) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3140 D c i k ec81416_4995_1_1845 Bool.false (nat_lit 1) (ec81416_4995_1_3512 D c i k)

private theorem ec81416_4995_1_3549 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2426 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1378 ec81416_4995_1_1962) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3127 D c i k (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2426 D i k) ec81416_4995_1_1378 ec81416_4995_1_1962 (ec81416_4995_1_3112 D c i k ec81416_4995_1_240 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2536 c i k) (ec81416_4995_1_3389 D c i k)) (ec81416_4995_1_3141 D c i k (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2252 k) ec81416_4995_1_1611 ec81416_4995_1_1631 (ec81416_4995_1_3117 D c i k ec81416_4995_1_943 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_3008 D c i k) (ec81416_4995_1_3317 D c i k)) (ec81416_4995_1_3117 D c i k ec81416_4995_1_987 (ec81416_4995_1_2252 k) (ec81416_4995_1_3016 D c i k) (ec81416_4995_1_3307 D c i k)))

private theorem ec81416_4995_1_3550 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1378 ec81416_4995_1_1962) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3549 D c i k (ec81416_4995_1_2401 D i k)

private theorem ec81416_4995_1_3553 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1425 ec81416_4995_1_1308) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3133 D c i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1425 ec81416_4995_1_1308 (ec81416_4995_1_3112 D c i k ec81416_4995_1_458 (ec81416_4995_1_2297 i) (ec81416_4995_1_2736 D c i k) (ec81416_4995_1_3381 D c i k)) (ec81416_4995_1_3117 D c i k ec81416_4995_1_16 (ec81416_4995_1_2281 i) ec81416_4995_1_412 (ec81416_4995_1_3396 D c i k))

private theorem ec81416_4995_1_3557 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1425 ec81416_4995_1_1308) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3553 D c i k (ec81416_4995_1_2821 i)

private theorem ec81416_4995_1_3559 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ (nat_lit 524287)) ec81416_4995_1_2054) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3140 D c i k ec81416_4995_1_2054 Bool.false (nat_lit 524287) (ec81416_4995_1_3550 D c i k)

private theorem ec81416_4995_1_3564 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_1800) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3140 D c i k ec81416_4995_1_1800 Bool.false (nat_lit 1) (ec81416_4995_1_3557 D c i k)

private theorem ec81416_4995_1_3565 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2399 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1351 ec81416_4995_1_1368) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3128 D c i k (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2399 D i k) ec81416_4995_1_1351 ec81416_4995_1_1368 (ec81416_4995_1_3112 D c i k ec81416_4995_1_135 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2340 i) (ec81416_4995_1_3393 D c i k)) (ec81416_4995_1_3391 D c i k)

private theorem ec81416_4995_1_3575 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_1917 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1816 ec81416_4995_1_1917) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_1816 ec81416_4995_1_1917 Bool.false Bool.true (ec81416_4995_1_3564 D c i k)

private theorem ec81416_4995_1_3586 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3118 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2399 D i k) ec81416_4995_1_292) (Nat.add ec81416_4995_1_1368 ec81416_4995_1_1301) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3141 D c i k (ec81416_4995_1_2399 D i k) ec81416_4995_1_292 ec81416_4995_1_1368 ec81416_4995_1_1301 (ec81416_4995_1_3391 D c i k) (ec81416_4995_1_3405 D c i k)

private theorem ec81416_4995_1_3595 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2019 ec81416_4995_1_1859) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_2019 ec81416_4995_1_1859 Bool.false Bool.false (ec81416_4995_1_3140 D c i k ec81416_4995_1_2014 Bool.false (nat_lit 34359738367) (ec81416_4995_1_3133 D c i k (ec81416_4995_1_2302 i) (ec81416_4995_1_2307 i) ec81416_4995_1_1718 ec81416_4995_1_1698 (ec81416_4995_1_3112 D c i k ec81416_4995_1_1198 (ec81416_4995_1_2302 i) (ec81416_4995_1_3088 D c i k) (ec81416_4995_1_3116 D c i k)) (ec81416_4995_1_3117 D c i k ec81416_4995_1_1182 (ec81416_4995_1_2307 i) (ec81416_4995_1_3085 D c i k) (ec81416_4995_1_3184 D c i k)) (ec81416_4995_1_2410 i))) (ec81416_4995_1_3525 D c i k)

private theorem ec81416_4995_1_3601 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_2184 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2120 ec81416_4995_1_2184) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_2120 ec81416_4995_1_2184 Bool.false Bool.true (ec81416_4995_1_3595 D c i k)

private theorem ec81416_4995_1_3604 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2275 c k) (ec81416_4995_1_2249 c k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1659 ec81416_4995_1_1857) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3128 D c i k (ec81416_4995_1_2275 c k) (ec81416_4995_1_2249 c k) ec81416_4995_1_1659 ec81416_4995_1_1857 (ec81416_4995_1_3136 D c i k (ec81416_4995_1_2255 c k) ec81416_4995_1_1644 (nat_lit 65536) (ec81416_4995_1_3112 D c i k ec81416_4995_1_1031 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3038 D c i k) (ec81416_4995_1_3293 D c i k))) (ec81416_4995_1_3502 D c i k)

private theorem ec81416_4995_1_3606 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1659 ec81416_4995_1_1857) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3604 D c i k (ec81416_4995_1_2520 c hc k a)

private theorem ec81416_4995_1_3609 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2043) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3140 D c i k ec81416_4995_1_2043 Bool.true (nat_lit 15) (ec81416_4995_1_3606 D c hc i k a)

private theorem ec81416_4995_1_3611 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_2072 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2050 ec81416_4995_1_2072) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_2050 ec81416_4995_1_2072 Bool.true Bool.true (ec81416_4995_1_3609 D c hc i k a)

private theorem ec81416_4995_1_3616 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2313 c i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1941 ec81416_4995_1_1344) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3133 D c i k (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_1941 ec81416_4995_1_1344 (ec81416_4995_1_3129 D c i k (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_1542 ec81416_4995_1_1566 (ec81416_4995_1_3112 D c i k ec81416_4995_1_798 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2959 D c i k) (ec81416_4995_1_3346 D c i k)) (ec81416_4995_1_3112 D c i k ec81416_4995_1_850 (ec81416_4995_1_2253 i) (ec81416_4995_1_2967 D c i k) (ec81416_4995_1_3335 D c i k))) (ec81416_4995_1_3117 D c i k ec81416_4995_1_135 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2340 i) (ec81416_4995_1_3393 D c i k))

private theorem ec81416_4995_1_3618 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1941 ec81416_4995_1_1344) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3616 D c i k (ec81416_4995_1_2318 c i k)

private theorem ec81416_4995_1_3624 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2032) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3140 D c i k ec81416_4995_1_2032 Bool.false (nat_lit 15) (ec81416_4995_1_3618 D c i k)

private theorem ec81416_4995_1_3630 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_2056 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2040 ec81416_4995_1_2056) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_2040 ec81416_4995_1_2056 Bool.false Bool.false (ec81416_4995_1_3624 D c i k)

private theorem ec81416_4995_1_3643 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1978 ec81416_4995_1_2129) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_1978 ec81416_4995_1_2129 Bool.false Bool.false (ec81416_4995_1_3140 D c i k ec81416_4995_1_1973 Bool.false (nat_lit 15) (ec81416_4995_1_3133 D c i k (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) ec81416_4995_1_1688 ec81416_4995_1_1573 (ec81416_4995_1_3112 D c i k ec81416_4995_1_1139 (ec81416_4995_1_2278 i) (ec81416_4995_1_3068 D c i k) (ec81416_4995_1_3226 D c i k)) (ec81416_4995_1_3117 D c i k ec81416_4995_1_850 (ec81416_4995_1_2253 i) (ec81416_4995_1_2967 D c i k) (ec81416_4995_1_3335 D c i k)) (ec81416_4995_1_2263 i))) (ec81416_4995_1_3459 D c i k)

private theorem ec81416_4995_1_3645 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_2153 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2167 ec81416_4995_1_2153) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_2167 ec81416_4995_1_2153 Bool.false Bool.false (ec81416_4995_1_3643 D c i k)

private theorem ec81416_4995_1_3664 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1326 ec81416_4995_1_1714) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3128 D c i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_1326 ec81416_4995_1_1714 (ec81416_4995_1_3136 D c i k ec81416_4995_1_153 ec81416_4995_1_1282 (nat_lit 18446744073709551616) (ec81416_4995_1_3112 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2535301200161310898501254644004)) (ec81416_4995_1_3400 D c i k))) (ec81416_4995_1_3182 D c i k) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3667 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ (nat_lit 34359738363)) ec81416_4995_1_1934) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3140 D c i k ec81416_4995_1_1934 Bool.true (nat_lit 34359738363) (ec81416_4995_1_3664 D c i genericMarker k)

private theorem ec81416_4995_1_3670 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_1945 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1946 ec81416_4995_1_1945) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_1946 ec81416_4995_1_1945 Bool.true Bool.false (ec81416_4995_1_3667 D c i genericMarker k)

private theorem ec81416_4995_1_3674 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2472 D i k) (ec81416_4995_1_2449 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1539 ec81416_4995_1_1784) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3128 D c i k (ec81416_4995_1_2472 D i k) (ec81416_4995_1_2449 D i k) ec81416_4995_1_1539 ec81416_4995_1_1784 (ec81416_4995_1_3136 D c i k (ec81416_4995_1_2451 D i k) ec81416_4995_1_1528 (nat_lit 65536) (ec81416_4995_1_3112 D c i k ec81416_4995_1_780 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2910 D c i k) (ec81416_4995_1_3353 D c i k))) (ec81416_4995_1_3586 D c i k)

private theorem ec81416_4995_1_3675 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1850 ec81416_4995_1_1361) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3506 D c i genericMarker k (ec81416_4995_1_3140 D c i k ec81416_4995_1_1318 Bool.true (nat_lit 633825300040327723903740280831) (ec81416_4995_1_3128 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_1280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_3118 D c i k)) (ec81416_4995_1_3403 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_4995_1_3677 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_2171 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2006 ec81416_4995_1_2171) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_2006 ec81416_4995_1_2171 Bool.true Bool.true (ec81416_4995_1_3675 D c i genericMarker k)

private theorem ec81416_4995_1_3681 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1871 ec81416_4995_1_1932) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3504 D c i k (ec81416_4995_1_3122 D c i k (ec81416_4995_1_166 c) (ec81416_4995_1_2230 D c) ec81416_4995_1_1678 ec81416_4995_1_1402 (ec81416_4995_1_3136 D c i k (ec81416_4995_1_94 c) ec81416_4995_1_1664 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_3118 D c i k) (ec81416_4995_1_50 c) ec81416_4995_1_1664 (ec81416_4995_1_3117 D c i k ec81416_4995_1_1091 (ec81416_4995_1_50 c) (ec81416_4995_1_3043 D c i k) (ec81416_4995_1_3277 D c i k)))) (ec81416_4995_1_3117 D c i k ec81416_4995_1_375 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2713 D c i k) (ec81416_4995_1_3385 D c i k)) (ec81416_4995_1_2221 D c))

private theorem ec81416_4995_1_3696 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2050 ec81416_4995_1_2072) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3611 D c hc i k a (ec81416_4995_1_3462 D c i k)

private theorem ec81416_4995_1_3704 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1946 ec81416_4995_1_1945) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3670 D c i genericMarker k (ec81416_4995_1_3432 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3706 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2040 ec81416_4995_1_2056) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3630 D c i k (ec81416_4995_1_3559 D c i k)

private theorem ec81416_4995_1_3709 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_1948 ec81416_4995_1_2101) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_1948 ec81416_4995_1_2101 Bool.false Bool.false (ec81416_4995_1_3140 D c i k ec81416_4995_1_1939 Bool.false (nat_lit 1) (ec81416_4995_1_3133 D c i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_1323 ec81416_4995_1_1730 (ec81416_4995_1_3112 D c i k ec81416_4995_1_16 (ec81416_4995_1_2281 i) ec81416_4995_1_412 (ec81416_4995_1_3396 D c i k)) (ec81416_4995_1_3138 D c i k (ec81416_4995_1_2302 i) ec81416_4995_1_1714 (nat_lit 2) (ec81416_4995_1_3182 D c i k)) (ec81416_4995_1_2651 i))) (ec81416_4995_1_3681 D c i k)

private theorem ec81416_4995_1_3712 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2091 ec81416_4995_1_2160) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_2091 ec81416_4995_1_2160 Bool.false Bool.true (ec81416_4995_1_3140 D c i k ec81416_4995_1_2086 Bool.false (nat_lit 1048575) (ec81416_4995_1_3133 D c i k (ec81416_4995_1_2266 c k) (ec81416_4995_1_2255 c k) ec81416_4995_1_1990 ec81416_4995_1_1639 (ec81416_4995_1_3129 D c i k (ec81416_4995_1_50 c) (ec81416_4995_1_2235 k) ec81416_4995_1_1656 ec81416_4995_1_1675 (ec81416_4995_1_3112 D c i k ec81416_4995_1_1091 (ec81416_4995_1_50 c) (ec81416_4995_1_3043 D c i k) (ec81416_4995_1_3277 D c i k)) (ec81416_4995_1_3112 D c i k ec81416_4995_1_1117 (ec81416_4995_1_2235 k) (ec81416_4995_1_3051 D c i k) (ec81416_4995_1_3262 D c i k))) (ec81416_4995_1_3117 D c i k ec81416_4995_1_1031 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3038 D c i k) (ec81416_4995_1_3293 D c i k)) (ec81416_4995_1_2510 c hc k a))) (ec81416_4995_1_3696 D c hc i k a)

private theorem ec81416_4995_1_3720 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2167 ec81416_4995_1_2153) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3645 D c i k (ec81416_4995_1_3709 D c i k)

private theorem ec81416_4995_1_3722 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2120 ec81416_4995_1_2184) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3601 D c i k (ec81416_4995_1_3712 D c hc i k a)

private theorem ec81416_4995_1_3723 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) ec81416_4995_1_2193 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add ec81416_4995_1_2199 ec81416_4995_1_2193) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3130 D c i k ec81416_4995_1_2199 ec81416_4995_1_2193 Bool.true Bool.true (ec81416_4995_1_3722 D c hc i k a)

private theorem ec81416_4995_1_3800 :
    ∀ (D i : Nat) (k : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LT.lt Real Real.instLT (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LE.le Real Real.instLE (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_91 D) → @LE.le Real Real.instLE (ec81416_4995_1_91 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2325 i k) → @LE.le Real Real.instLE (ec81416_4995_1_2325 i k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_91 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2325 i k)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_91 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2325 i k)))))))))))))) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2397 D i k

private theorem ec81416_4995_1_3861 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3140 D c i k

private theorem ec81416_4995_1_3889 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3118 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3130 D c i k

private theorem ec81416_4995_1_3951 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2316 c i k) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3219 c hc i k a

private theorem ec81416_4995_1_3957 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (ec81416_4995_1_3771 c i k) (ec81416_4995_1_3792 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec81416_4995_1_3792 D i k) (ec81416_4995_1_3771 c i k) h

private theorem ec81416_4995_1_3958 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3771 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3792 D i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec81416_4995_1_3771 c i k) (ec81416_4995_1_3792 D i k) (ec81416_4995_1_3957 D c i k h) (ec81416_4995_1_3951 c hc i k a)

private theorem ec81416_4995_1_3959 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_3792 D i k) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_3771 c i k) (ec81416_4995_1_3792 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_3771 c i k) (ec81416_4995_1_3951 c hc i k a)) (ec81416_4995_1_3957 D c i k h)

private theorem ec81416_4995_1_3960 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3792 D i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_3792 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_3792 D i k)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_3792 D i k) (ec81416_4995_1_3959 D c hc i k a h))

private theorem ec81416_4995_1_3961_q846_oai :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4995_1_91 D) (ec81416_4995_1_2325 i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ (ec81416_4995_1_3800 D i k).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_91 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_91 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec81416_4995_1_3804 D i k) ec81416_4995_1_153 (ec81416_4995_1_2368 D i k).2.1 (ec81416_4995_1_3457 D c i k (ec81416_4995_1_3889 D c i k ec81416_4995_1_2209 ec81416_4995_1_2212 Bool.true Bool.true (ec81416_4995_1_3889 D c i k ec81416_4995_1_2188 ec81416_4995_1_2195 Bool.true Bool.false (ec81416_4995_1_3677 D c i genericMarker k (ec81416_4995_1_3889 D c i k ec81416_4995_1_1807 ec81416_4995_1_2150 Bool.true Bool.false (ec81416_4995_1_3861 D c i k ec81416_4995_1_1797 Bool.true (nat_lit 15) (ec81416_4995_1_3565 D c i k (ec81416_4995_1_3957 D c i k h))) (ec81416_4995_1_3706 D c i k))) (ec81416_4995_1_3720 D c i k)) (ec81416_4995_1_3723 D c hc i k a (ec81416_4995_1_3889 D c i k ec81416_4995_1_2139 ec81416_4995_1_2163 Bool.true Bool.true (ec81416_4995_1_3479 D c i genericMarker k (ec81416_4995_1_3575 D c i k (ec81416_4995_1_3861 D c i k ec81416_4995_1_1907 Bool.true (nat_lit 34358689791) (ec81416_4995_1_3417 D c i k (ec81416_4995_1_3958 D c hc i k a h))))) (ec81416_4995_1_3889 D c i k ec81416_4995_1_2013 ec81416_4995_1_2114 Bool.true Bool.true (ec81416_4995_1_3861 D c i k ec81416_4995_1_2008 Bool.true (nat_lit 524271) (ec81416_4995_1_3674 D c i k (ec81416_4995_1_3960 D c hc i k a h))) (ec81416_4995_1_3704 D c hc i genericMarker k a)))))))) (ec81416_4995_1_3360 D c i genericMarker k a)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3961_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3961_q846_oai
