-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.high_polylog_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:20:27.679491+00:00
-- url     : https://prove2.me/submissions/2789358a-9915-4120-8ca5-22a844eafc57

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
import Theorems.hex_fc.hex_fd.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_3954_q846
import Theorems.hex_4d.hex_fb.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_3961_q846
import Theorems.hex_f5.hex_b3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_3962_q846
import Theorems.hex_da.hex_db.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_4085_q846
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

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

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

private theorem ec81416_4995_1_92 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec81416_4995_1_116 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec81416_4995_1_146 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec81416_4995_1_92 (nat_lit 0)

private theorem ec81416_4995_1_154 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec81416_4995_1_146 (nat_lit 1)

private theorem ec81416_4995_1_155 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec81416_4995_1_146 (nat_lit 0)

private theorem ec81416_4995_1_159 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec81416_4995_1_116 (nat_lit 64)

private theorem ec81416_4995_1_165 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec81416_4995_1_116 (nat_lit 1)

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

private theorem ec81416_4995_1_2093 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4995_1_174 D)) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ (ec81416_4995_1_1269 D c (ec81416_4995_1_174 D) (ec81416_4995_1_1254 D c (ec81416_4995_1_148 c) (ec81416_4995_1_246 D) (ec81416_4995_1_1915 D c))).1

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

private theorem ec81416_4995_1_2218 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4995_1_174 D)) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2093 D c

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

private theorem ec81416_4995_1_2294 :
    ∀ (i : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2278 i)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2278 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2278 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  fun (i : Nat) ↦ ec81416_4995_1_155 (ec81416_4995_1_2278 i)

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

private theorem ec81416_4995_1_2373 :
    ∀ (i : Nat) (k : Real), (@LE.le Real Real.instLE (ec81416_4995_1_2259 i k) (ec81416_4995_1_2267 i) → False) → @LT.lt Real Real.instLT (ec81416_4995_1_2267 i) (ec81416_4995_1_2259 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2259 i k) (ec81416_4995_1_2267 i)

private theorem ec81416_4995_1_2376 :
    ∀ (i : Nat) (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2259 i k) ec81416_4995_1_144)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_4995_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2259 i k))) :=
  fun (i : Nat) (k : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec81416_4995_1_2259 i k) ec81416_4995_1_144 ((by decide +kernel))).2.2.1

private theorem ec81416_4995_1_2377 :
    ∀ (D i : Nat) (k : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec81416_4995_1_2286 i k) D)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast D) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2286 i k))) :=
  fun (D i : Nat) (k : Real) ↦ (ec81416_4995_1_2368 D i k).1

private theorem ec81416_4995_1_2393 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2284 i).2.1 (ec81416_4995_1_2248 i)

private theorem ec81416_4995_1_2394 :
    ∀ (i : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2287 i).1 (ec81416_4995_1_2264 i)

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

private theorem ec81416_4995_1_2446 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2429 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2429 i k)

private theorem ec81416_4995_1_2450 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2429 i k)

private theorem ec81416_4995_1_2453 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_188 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)

private theorem ec81416_4995_1_2455 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2253 i) (ec81416_4995_1_2278 i) (ec81416_4995_1_2263 i)

private theorem ec81416_4995_1_2456 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_221 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2459 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) ec81416_4995_1_105 (ec81416_4995_1_2448 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_200 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2461 :
    ∀ (i : Nat) (k : Real), (@LE.le Real Real.instLE (ec81416_4995_1_2321 i k) (ec81416_4995_1_2300 i) → False) → @LT.lt Real Real.instLT (ec81416_4995_1_2300 i) (ec81416_4995_1_2321 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2321 i k) (ec81416_4995_1_2300 i)

private theorem ec81416_4995_1_2462 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)

private theorem ec81416_4995_1_2463 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)

private theorem ec81416_4995_1_2464 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_205 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2465 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_188 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)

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

private theorem ec81416_4995_1_2593 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) d t :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)

private theorem ec81416_4995_1_2595 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)

private theorem ec81416_4995_1_2596 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_370 d) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)

private theorem ec81416_4995_1_2600 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_370 d) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)

private theorem ec81416_4995_1_2602 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2594 D i k)

private theorem ec81416_4995_1_2603 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2594 D i k)

private theorem ec81416_4995_1_2605 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2606 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k)

private theorem ec81416_4995_1_2607 :
    ∀ (D i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2594 D i k)

private theorem ec81416_4995_1_2611 :
    ∀ (D i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) (Nat.add k_1 l) Bool.true :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2594 D i k)

private theorem ec81416_4995_1_2612 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2597 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2597 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2597 i k)

private theorem ec81416_4995_1_2613 :
    ∀ (D i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2594 D i k)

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

private theorem ec81416_4995_1_2678 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)

private theorem ec81416_4995_1_2679 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) d t :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)

private theorem ec81416_4995_1_2681 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_320 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)

private theorem ec81416_4995_1_2682 :
    ∀ (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_320 d) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k)

private theorem ec81416_4995_1_2683 :
    ∀ (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2677 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2677 c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2677 c i k) (Nat.add k_1 l) Bool.false :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2677 c i k)

private theorem ec81416_4995_1_2684 :
    ∀ (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2677 c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2677 c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2677 c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2677 c i k)

private theorem ec81416_4995_1_2685 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) d t :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)

private theorem ec81416_4995_1_2687 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_317 d) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)

private theorem ec81416_4995_1_2689 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)

private theorem ec81416_4995_1_2692 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_317 d) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)

private theorem ec81416_4995_1_2694 :
    ∀ (D i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) (Nat.add k_1 l) Bool.true :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2691 D i k)

private theorem ec81416_4995_1_2695 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2691 D i k)

private theorem ec81416_4995_1_2696 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2691 D i k)

private theorem ec81416_4995_1_2698 :
    ∀ (D i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2691 D i k)

private theorem ec81416_4995_1_2700 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_376 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2701 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2702 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_376 (ec81416_4995_1_2676 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2703 :
    ∀ (D i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2691 D i k)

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

private theorem ec81416_4995_1_2710 :
    ∀ (D i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) ec81416_4995_1_153 ec81416_4995_1_477 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_477) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2696 D i k ec81416_4995_1_153 ec81416_4995_1_477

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

private theorem ec81416_4995_1_2742 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2245 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2245 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2257 i k (ec81416_4995_1_2728 D c i genericMarker)

private theorem ec81416_4995_1_2744 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2728 D c i genericMarker)

private theorem ec81416_4995_1_2745 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) ec81416_4995_1_112 (ec81416_4995_1_2322 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2463 i k ec81416_4995_1_112 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2322 i k) (ec81416_4995_1_2462 i k)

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

private theorem ec81416_4995_1_2810 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_191 (ec81416_4995_1_2475 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2593 D i k ec81416_4995_1_191 ec81416_4995_1_763 (ec81416_4995_1_2475 D i k) (ec81416_4995_1_2595 D i k)

private theorem ec81416_4995_1_2811 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) ec81416_4995_1_138 (ec81416_4995_1_2504 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2606 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)

private theorem ec81416_4995_1_2812 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) ec81416_4995_1_72 ec81416_4995_1_512 :=
  fun (i : Nat) ↦ ec81416_4995_1_2405 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)

private theorem ec81416_4995_1_2819 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) (ec81416_4995_1_2245 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_188 ec81416_4995_1_28) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2453 i k ec81416_4995_1_28 (ec81416_4995_1_2245 i) (ec81416_4995_1_2241 k) (ec81416_4995_1_2745 i k)

private theorem ec81416_4995_1_2820 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) ec81416_4995_1_28 (ec81416_4995_1_2241 k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2463 i k ec81416_4995_1_28 (ec81416_4995_1_2245 i) (ec81416_4995_1_2241 k) (ec81416_4995_1_2745 i k)

private theorem ec81416_4995_1_2821 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2273 i)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2256 i) (ec81416_4995_1_2273 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2256 i) (ec81416_4995_1_2242 i) (ec81416_4995_1_2273 i) (ec81416_4995_1_2729 i) (ec81416_4995_1_2243 i))

private theorem ec81416_4995_1_2822 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_133 (ec81416_4995_1_2386 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2625 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i)

private theorem ec81416_4995_1_2829 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)

private theorem ec81416_4995_1_2831 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)

private theorem ec81416_4995_1_2833 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)

private theorem ec81416_4995_1_2838 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_725 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)

private theorem ec81416_4995_1_2843 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2834 D c i k)

private theorem ec81416_4995_1_2845 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2834 D c i k)

private theorem ec81416_4995_1_2847 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2834 D c i k)

private theorem ec81416_4995_1_2848 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2834 D c i k)

private theorem ec81416_4995_1_2851 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2834 D c i k)

private theorem ec81416_4995_1_2852 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2834 D c i k)

private theorem ec81416_4995_1_2853 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2834 D c i k)

private theorem ec81416_4995_1_2859 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) ec81416_4995_1_153 ec81416_4995_1_781 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_781) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2853 D c i k ec81416_4995_1_153 ec81416_4995_1_781

private theorem ec81416_4995_1_2860 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) ec81416_4995_1_186 (ec81416_4995_1_2546 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2644 i ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i) (ec81416_4995_1_2640 i)

private theorem ec81416_4995_1_2862 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) ec81416_4995_1_763 ec81416_4995_1_966 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_763) (Nat.mul n ec81416_4995_1_966) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2853 D c i k ec81416_4995_1_763 ec81416_4995_1_966

private theorem ec81416_4995_1_2870 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_237 (ec81416_4995_1_2452 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)

private theorem ec81416_4995_1_2873 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2409 i k)) k (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_218 (nat_lit 1)) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2423 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2807 i k)

private theorem ec81416_4995_1_2890 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) d t :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)

private theorem ec81416_4995_1_2893 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)

private theorem ec81416_4995_1_2895 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_765 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)

private theorem ec81416_4995_1_2896 :
    ∀ (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348274528111636334567940) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348274528111636334567940) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348274528111636334567940) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_765 d) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)

private theorem ec81416_4995_1_2897 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_357 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2415 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4995_1_2812 i)

private theorem ec81416_4995_1_2898 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2889 i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2889 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2889 i k)

private theorem ec81416_4995_1_2899 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2889 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2889 i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add k_1 l) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2889 i k)

private theorem ec81416_4995_1_2900 :
    ∀ (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2889 i k)

private theorem ec81416_4995_1_2901 :
    ∀ (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2889 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2889 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2889 i k)

private theorem ec81416_4995_1_2902 :
    ∀ (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2889 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2889 i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add k_1 l) Bool.true :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2889 i k)

private theorem ec81416_4995_1_2903 :
    ∀ (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2889 i k)

private theorem ec81416_4995_1_2907 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_1567 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.mul (Nat.succ (nat_lit 4)) ec81416_4995_1_1567) Bool.true :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2903 i k ec81416_4995_1_1567 Bool.true (nat_lit 4)

private theorem ec81416_4995_1_2912 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) ec81416_4995_1_188 (ec81416_4995_1_2562 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2679 c i k ec81416_4995_1_188 (ec81416_4995_1_2253 i) (ec81416_4995_1_2562 c i k) (ec81416_4995_1_2678 c i k)

private theorem ec81416_4995_1_2922 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_217 (ec81416_4995_1_2534 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2685 D i k ec81416_4995_1_217 (ec81416_4995_1_2299 i) (ec81416_4995_1_2534 D i k) (ec81416_4995_1_2689 D i k)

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

private theorem ec81416_4995_1_2952 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_140 ec81416_4995_1_829 :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2593 D i k ec81416_4995_1_140 (ec81416_4995_1_2414 D i k) ec81416_4995_1_829 (ec81416_4995_1_2810 D i k)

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

private theorem ec81416_4995_1_2983 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)

private theorem ec81416_4995_1_2984 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)

private theorem ec81416_4995_1_2986 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_900 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)

private theorem ec81416_4995_1_2987 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_900 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)

private theorem ec81416_4995_1_2989 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)

private theorem ec81416_4995_1_2990 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_909 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)

private theorem ec81416_4995_1_2991 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_909 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)

private theorem ec81416_4995_1_2992 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)

private theorem ec81416_4995_1_2993 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2985 D c i k)

private theorem ec81416_4995_1_2994 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2988 D c i k)

private theorem ec81416_4995_1_2995 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2985 D c i k)

private theorem ec81416_4995_1_2996 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2985 D c i k)

private theorem ec81416_4995_1_2997 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2985 D c i k)

private theorem ec81416_4995_1_2998 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2988 D c i k)

private theorem ec81416_4995_1_2999 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2988 D c i k)

private theorem ec81416_4995_1_3000 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2988 D c i k)

private theorem ec81416_4995_1_3001 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_218 (ec81416_4995_1_2518 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2316 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_218 (nat_lit 1)) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2544 c i k (nat_lit 1) (ec81416_4995_1_2316 c i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2923 c i k)

private theorem ec81416_4995_1_3002 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2985 D c i k)

private theorem ec81416_4995_1_3003 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2985 D c i k)

private theorem ec81416_4995_1_3004 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2988 D c i k)

private theorem ec81416_4995_1_3005 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2988 D c i k)

private theorem ec81416_4995_1_3009 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_83 ec81416_4995_1_437 :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2593 D i k ec81416_4995_1_83 ec81416_4995_1_273 ec81416_4995_1_437 (ec81416_4995_1_2952 D i k)

private theorem ec81416_4995_1_3019 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) ec81416_4995_1_112 (ec81416_4995_1_2494 c i k) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2679 c i k ec81416_4995_1_112 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2494 c i k) (ec81416_4995_1_2912 c i k)

private theorem ec81416_4995_1_3022 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)

private theorem ec81416_4995_1_3023 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1113 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)

private theorem ec81416_4995_1_3024 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1113 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)

private theorem ec81416_4995_1_3025 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_145 (ec81416_4995_1_2468 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2685 D i k ec81416_4995_1_145 ec81416_4995_1_763 (ec81416_4995_1_2468 D i k) (ec81416_4995_1_2922 D i k)

private theorem ec81416_4995_1_3026 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)

private theorem ec81416_4995_1_3028 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3029 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3030 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3031 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3032 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3033 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3034 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3035 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3036 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3039 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_3027 D c i k)

private theorem ec81416_4995_1_3042 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2256 i) ec81416_4995_1_1049) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ (ec81416_4995_1_2305 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2242 i) (ec81416_4995_1_2256 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) ((ec81416_4995_1_2284 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2237 i) (ec81416_4995_1_2728 D c i genericMarker) (ec81416_4995_1_2262 i))) (ec81416_4995_1_2407 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2256 i) (ec81416_4995_1_2242 i) (ec81416_4995_1_2729 i)))

private theorem ec81416_4995_1_3047 :
    ∀ (D i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_370 (nat_lit 1)) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2600 D i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838886360)) (ec81416_4995_1_3009 D i k)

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

private theorem ec81416_4995_1_3072 :
    ∀ (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2267 i) (ec81416_4995_1_2259 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) (Nat.add ec81416_4995_1_587 ec81416_4995_1_610) Bool.true :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2454 i k) (ec81416_4995_1_2267 i) (ec81416_4995_1_2259 i k) ec81416_4995_1_587 ec81416_4995_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2454 i k) (ec81416_4995_1_2245 i) ec81416_4995_1_470 (nat_lit 2) (ec81416_4995_1_2465 i k ec81416_4995_1_28 (ec81416_4995_1_2245 i) (ec81416_4995_1_2241 k) (ec81416_4995_1_2745 i k))) (ec81416_4995_1_2453 i k ec81416_4995_1_112 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2322 i k) (ec81416_4995_1_2462 i k))

private theorem ec81416_4995_1_3091 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_256 (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (Nat.add ec81416_4995_1_872 ec81416_4995_1_908) ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (Nat.mul (nat_lit 2097152) ec81416_4995_1_305) (ec81416_4995_1_247 ec81416_4995_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2222 D c) ec81416_4995_1_153 ec81416_4995_1_305 (nat_lit 2097152) (ec81416_4995_1_2216 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2220 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2222 D c) ec81416_4995_1_872 ec81416_4995_1_908 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2222 D c) ec81416_4995_1_808 Bool.false (nat_lit 1048575) (ec81416_4995_1_2234 D c ec81416_4995_1_270 ec81416_4995_1_741 ec81416_4995_1_409 ec81416_4995_1_488 (ec81416_4995_1_2225 D c ec81416_4995_1_153 ec81416_4995_1_351 (nat_lit 2) (ec81416_4995_1_2220 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_4995_1_741 ec81416_4995_1_270 ec81416_4995_1_969))) (ec81416_4995_1_2234 D c ec81416_4995_1_777 (ec81416_4995_1_2230 D c) ec81416_4995_1_543 ec81416_4995_1_534 (ec81416_4995_1_2225 D c ec81416_4995_1_741 ec81416_4995_1_414 (nat_lit 1048576) (ec81416_4995_1_2220 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (ec81416_4995_1_2219 D c)))) (ec81416_4995_1_2755 D c i genericMarker)

private theorem ec81416_4995_1_3093 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)

private theorem ec81416_4995_1_3094 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1208 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)

private theorem ec81416_4995_1_3095 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1208 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)

private theorem ec81416_4995_1_3096 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)

private theorem ec81416_4995_1_3097 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3098 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3099 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3100 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3101 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3102 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3103 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3104 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_325 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2646 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i)

private theorem ec81416_4995_1_3105 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3106 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_3092 D c i k)

private theorem ec81416_4995_1_3107 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) Bool.true → @LE.le Real Real.instLE (ec81416_4995_1_2245 i) k :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) (ec81416_4995_1_2245 i) k ec81416_4995_1_467 (ec81416_4995_1_249 (nat_lit 1)) (ec81416_4995_1_2819 i k) (ec81416_4995_1_2465 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_4995_1_2820 i k)) (nat_lit 0) ((by decide +kernel)) Bool.true

private theorem ec81416_4995_1_3108 :
    ∀ (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) ec81416_4995_1_28 (ec81416_4995_1_2334 i) :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2679 c i k ec81416_4995_1_28 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2334 i) (ec81416_4995_1_3019 c i k)

private theorem ec81416_4995_1_3111 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_7 ec81416_4995_1_466 :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2685 D i k ec81416_4995_1_7 (ec81416_4995_1_2414 D i k) ec81416_4995_1_466 (ec81416_4995_1_3025 D i k)

private theorem ec81416_4995_1_3113 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) d t :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)

private theorem ec81416_4995_1_3115 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1249 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)

private theorem ec81416_4995_1_3120 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496660954054948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496660954054948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496660954054948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1249 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)

private theorem ec81416_4995_1_3121 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)

private theorem ec81416_4995_1_3123 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3124 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3125 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3126 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3131 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3132 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3134 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3135 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3137 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3139 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_3119 D c i k)

private theorem ec81416_4995_1_3142 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_376 ec81416_4995_1_29) :=
  fun (i : Nat) ↦ ec81416_4995_1_2704 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3143 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_29 (ec81416_4995_1_2400 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3144 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 ec81416_4995_1_686) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2831 D c i k ec81416_4995_1_686 (ec81416_4995_1_2299 i) (ec81416_4995_1_2795 D c i k) (ec81416_4995_1_2829 D c i k)

private theorem ec81416_4995_1_3147 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_686 (ec81416_4995_1_2795 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2833 D c i k ec81416_4995_1_686 (ec81416_4995_1_2299 i) (ec81416_4995_1_2795 D c i k) (ec81416_4995_1_2829 D c i k)

private theorem ec81416_4995_1_3148 :
    ∀ (D i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_317 (nat_lit 1)) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2687 D i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886280)) (ec81416_4995_1_3111 D i k)

private theorem ec81416_4995_1_3149 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2429 i k) (Nat.add ec81416_4995_1_760 ec81416_4995_1_533) Bool.false :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2429 i k) (ec81416_4995_1_2268 i k) (ec81416_4995_1_2259 i k) ec81416_4995_1_760 ec81416_4995_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2429 i k) k (ec81416_4995_1_2245 i) ec81416_4995_1_338 ec81416_4995_1_436 (ec81416_4995_1_2434 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2807 i k)) (ec81416_4995_1_2434 i k ec81416_4995_1_12 (ec81416_4995_1_2245 i) (ec81416_4995_1_2246 k) (ec81416_4995_1_2734 i k))) (ec81416_4995_1_2423 i k ec81416_4995_1_105 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2312 i k) (ec81416_4995_1_2421 i k)) (ec81416_4995_1_2250 i k)

private theorem ec81416_4995_1_3151 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_731 (ec81416_4995_1_2828 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2890 i k ec81416_4995_1_731 (ec81416_4995_1_2302 i) (ec81416_4995_1_2828 i k) (ec81416_4995_1_2893 i k)

private theorem ec81416_4995_1_3153 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) ec81416_4995_1_890 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) (Bool.or Bool.false Bool.true) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2454 i k) ec81416_4995_1_1070 ec81416_4995_1_890 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2454 i k) (ec81416_4995_1_2259 i k) (ec81416_4995_1_2268 i k) ec81416_4995_1_571 ec81416_4995_1_773 (ec81416_4995_1_2465 i k ec81416_4995_1_112 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2322 i k) (ec81416_4995_1_2462 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2454 i k) k (ec81416_4995_1_2245 i) ec81416_4995_1_390 ec81416_4995_1_467 (ec81416_4995_1_2453 i k (nat_lit 1) k (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_4995_1_2820 i k)) (ec81416_4995_1_2819 i k)) (ec81416_4995_1_2250 i k))

private theorem ec81416_4995_1_3157 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_661 (ec81416_4995_1_2769 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2833 D c i k ec81416_4995_1_661 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2769 D i k) (ec81416_4995_1_3147 D c i k)

private theorem ec81416_4995_1_3158 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) (ec81416_4995_1_2230 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 ec81416_4995_1_661) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2831 D c i k ec81416_4995_1_661 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2769 D i k) (ec81416_4995_1_3147 D c i k)

private theorem ec81416_4995_1_3161 :
    ∀ (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2529 c i k) (Nat.add ec81416_4995_1_869 ec81416_4995_1_353) Bool.false :=
  fun (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2529 c i k) (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_869 ec81416_4995_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2529 c i k) (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_436 ec81416_4995_1_588 (ec81416_4995_1_2544 c i k ec81416_4995_1_12 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2359 c i k) (ec81416_4995_1_2800 c i k)) (ec81416_4995_1_2544 c i k ec81416_4995_1_105 (ec81416_4995_1_2253 i) (ec81416_4995_1_2440 c i k) (ec81416_4995_1_2528 c i k))) (ec81416_4995_1_2526 c i k (nat_lit 1) (ec81416_4995_1_2316 c i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2923 c i k)) (ec81416_4995_1_2318 c i k)

private theorem ec81416_4995_1_3162 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_840 (ec81416_4995_1_2968 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_840 (ec81416_4995_1_2302 i) (ec81416_4995_1_2968 D c i k) (ec81416_4995_1_2983 D c i k)

private theorem ec81416_4995_1_3163 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)) (ec81416_4995_1_2302 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_909 ec81416_4995_1_844) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2990 D c i k ec81416_4995_1_844 (ec81416_4995_1_2302 i) (ec81416_4995_1_2969 D c i k) (ec81416_4995_1_2984 D c i k)

private theorem ec81416_4995_1_3164 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_844 (ec81416_4995_1_2969 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_844 (ec81416_4995_1_2302 i) (ec81416_4995_1_2969 D c i k) (ec81416_4995_1_2984 D c i k)

private theorem ec81416_4995_1_3166 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_688 (ec81416_4995_1_2805 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2890 i k ec81416_4995_1_688 (ec81416_4995_1_2265 i) (ec81416_4995_1_2805 i k) (ec81416_4995_1_3151 i k)

private theorem ec81416_4995_1_3167 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_1074 (ec81416_4995_1_3012 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_1074 (ec81416_4995_1_2302 i) (ec81416_4995_1_3012 D c i k) (ec81416_4995_1_3022 D c i k)

private theorem ec81416_4995_1_3172 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_540 (ec81416_4995_1_2731 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2833 D c i k ec81416_4995_1_540 (ec81416_4995_1_2383 i k) (ec81416_4995_1_2731 D i k) (ec81416_4995_1_3157 D c i k)

private theorem ec81416_4995_1_3178 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_653 (ec81416_4995_1_2777 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2890 i k ec81416_4995_1_653 (ec81416_4995_1_2272 i) (ec81416_4995_1_2777 i k) (ec81416_4995_1_3166 i k)

private theorem ec81416_4995_1_3179 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)) (ec81416_4995_1_2272 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_765 ec81416_4995_1_653) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2895 i k ec81416_4995_1_653 (ec81416_4995_1_2272 i) (ec81416_4995_1_2777 i k) (ec81416_4995_1_3166 i k)

private theorem ec81416_4995_1_3180 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (ec81416_4995_1_2302 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1208 ec81416_4995_1_1178) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3094 D c i k ec81416_4995_1_1178 (ec81416_4995_1_2302 i) (ec81416_4995_1_3087 D c i k) (ec81416_4995_1_3093 D c i k)

private theorem ec81416_4995_1_3181 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1178 (ec81416_4995_1_3087 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1178 (ec81416_4995_1_2302 i) (ec81416_4995_1_3087 D c i k) (ec81416_4995_1_3093 D c i k)

private theorem ec81416_4995_1_3183 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) (ec81416_4995_1_2302 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1249 ec81416_4995_1_1197) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3115 D c i k ec81416_4995_1_1197 (ec81416_4995_1_2302 i) (ec81416_4995_1_3089 D c i k) (ec81416_4995_1_3121 D c i k)

private theorem ec81416_4995_1_3185 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_1197 (ec81416_4995_1_3089 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_1197 (ec81416_4995_1_2302 i) (ec81416_4995_1_3089 D c i k) (ec81416_4995_1_3121 D c i k)

private theorem ec81416_4995_1_3187 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) ec81416_4995_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 ec81416_4995_1_503) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2831 D c i k ec81416_4995_1_503 ec81416_4995_1_763 (ec81416_4995_1_2719 D i k) (ec81416_4995_1_3172 D c i k)

private theorem ec81416_4995_1_3188 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_503 (ec81416_4995_1_2719 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2833 D c i k ec81416_4995_1_503 ec81416_4995_1_763 (ec81416_4995_1_2719 D i k) (ec81416_4995_1_3172 D c i k)

private theorem ec81416_4995_1_3191 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_809 (ec81416_4995_1_2951 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_809 (ec81416_4995_1_2307 i) (ec81416_4995_1_2951 D c i k) (ec81416_4995_1_3164 D c i k)

private theorem ec81416_4995_1_3192 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_825 (ec81416_4995_1_2950 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_825 (ec81416_4995_1_2307 i) (ec81416_4995_1_2950 D c i k) (ec81416_4995_1_3162 D c i k)

private theorem ec81416_4995_1_3193 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2259 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_337 (ec81416_4995_1_2409 i k) (Nat.add ec81416_4995_1_417 ec81416_4995_1_1316) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2259 i k) (nat_lit 0) ec81416_4995_1_588 (ec81416_4995_1_2444 i k) (ec81416_4995_1_2740 i k) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2450 i k ec81416_4995_1_417 ec81416_4995_1_1316 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2429 i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero k (nat_lit 0) ec81416_4995_1_353 (ec81416_4995_1_2446 i k) (ec81416_4995_1_2873 i k) (ec81416_4995_1_2271 k a)) (ec81416_4995_1_2450 i k ec81416_4995_1_599 ec81416_4995_1_1079 Bool.false Bool.false (ec81416_4995_1_2445 i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (nat_lit 0) ec81416_4995_1_432 (ec81416_4995_1_2446 i k) (ec81416_4995_1_2806 i k) (ec81416_4995_1_2744 D c i genericMarker)) (ec81416_4995_1_3149 i k)))

private theorem ec81416_4995_1_3197 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (ec81416_4995_1_2288 i) (ec81416_4995_1_2276 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2259 i k) (ec81416_4995_1_2267 i) → False :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2259 i k) (ec81416_4995_1_2267 i)) (ec81416_4995_1_2276 i k) (ec81416_4995_1_2288 i) (ec81416_4995_1_165 (ec81416_4995_1_2259 i k) (ec81416_4995_1_2245 i) (ec81416_4995_1_3193 D c i genericMarker k a))

private theorem ec81416_4995_1_3199 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2281 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_204 (ec81416_4995_1_2448 i) (Nat.add ec81416_4995_1_492 ec81416_4995_1_740) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (nat_lit 0) ec81416_4995_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2457 i)) (ec81416_4995_1_2456 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2457 i) ec81416_4995_1_492 ec81416_4995_1_740 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2457 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2265 i) (nat_lit 0) ec81416_4995_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2457 i)) (ec81416_4995_1_2464 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (ec81416_4995_1_2971 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2457 i) (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_339 ec81416_4995_1_329 (ec81416_4995_1_2456 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2457 i) (ec81416_4995_1_2279 i) ec81416_4995_1_195 (nat_lit 2) (ec81416_4995_1_2464 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i))) (ec81416_4995_1_2629 i)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2393 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2821 i))

private theorem ec81416_4995_1_3200 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_546 (ec81416_4995_1_2750 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2890 i k ec81416_4995_1_546 (ec81416_4995_1_2279 i) (ec81416_4995_1_2750 i k) (ec81416_4995_1_3178 i k)

private theorem ec81416_4995_1_3202 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_326 (ec81416_4995_1_2686 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2833 D c i k ec81416_4995_1_326 (ec81416_4995_1_174 D) (ec81416_4995_1_2686 D i k) (ec81416_4995_1_3188 D c i k)

private theorem ec81416_4995_1_3203 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_1043 (ec81416_4995_1_2982 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_1043 (ec81416_4995_1_2278 i) (ec81416_4995_1_2982 D c i k) (ec81416_4995_1_3167 D c i k)

private theorem ec81416_4995_1_3209 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_184 (ec81416_4995_1_2670 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2833 D c i k ec81416_4995_1_184 ec81416_4995_1_741 (ec81416_4995_1_2670 D i k) (ec81416_4995_1_3202 D c i k)

private theorem ec81416_4995_1_3212 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_469 (ec81416_4995_1_2720 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2890 i k ec81416_4995_1_469 (ec81416_4995_1_2297 i) (ec81416_4995_1_2720 i k) (ec81416_4995_1_3200 i k)

private theorem ec81416_4995_1_3213 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_761 (ec81416_4995_1_2908 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_761 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_2908 D c i k) (ec81416_4995_1_3191 D c i k)

private theorem ec81416_4995_1_3214 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_783 (ec81416_4995_1_2906 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_783 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_2906 D c i k) (ec81416_4995_1_3192 D c i k)

private theorem ec81416_4995_1_3215 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) (ec81416_4995_1_2380 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_900 ec81416_4995_1_783) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2987 D c i k ec81416_4995_1_783 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_2906 D c i k) (ec81416_4995_1_3192 D c i k)

private theorem ec81416_4995_1_3218 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_118 (ec81416_4995_1_2406 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2833 D c i k ec81416_4995_1_118 (ec81416_4995_1_2414 D i k) (ec81416_4995_1_2406 i k) (ec81416_4995_1_3209 D c i k)

private theorem ec81416_4995_1_3219 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2316 c i k) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_337 (ec81416_4995_1_2518 c i k) (ec81416_4995_1_618 ec81416_4995_1_1350) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2316 c i k) (nat_lit 0) ec81416_4995_1_338 (ec81416_4995_1_2566 c i k) (ec81416_4995_1_3001 c i k) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2573 c i k ec81416_4995_1_599 ec81416_4995_1_1350 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2529 c i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2223 c k) (nat_lit 0) ec81416_4995_1_432 (ec81416_4995_1_2560 c i k) (ec81416_4995_1_2924 c i k) (ec81416_4995_1_2355 c hc k a)) (ec81416_4995_1_2573 c i k ec81416_4995_1_624 ec81416_4995_1_1088 Bool.false Bool.false (ec81416_4995_1_2554 c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2253 i) (nat_lit 0) ec81416_4995_1_533 (ec81416_4995_1_2560 c i k) (ec81416_4995_1_2794 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) (ec81416_4995_1_2394 i) (ec81416_4995_1_2455 i))) (ec81416_4995_1_3161 c i k)))

private theorem ec81416_4995_1_3221 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1152 (ec81416_4995_1_3070 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1152 (ec81416_4995_1_2307 i) (ec81416_4995_1_3070 D c i k) (ec81416_4995_1_3181 D c i k)

private theorem ec81416_4995_1_3222 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2307 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1208 ec81416_4995_1_1152) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3095 D c i k ec81416_4995_1_1152 (ec81416_4995_1_2307 i) (ec81416_4995_1_3070 D c i k) (ec81416_4995_1_3181 D c i k)

private theorem ec81416_4995_1_3224 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_298 (ec81416_4995_1_2642 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2890 i k ec81416_4995_1_298 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2642 i k) (ec81416_4995_1_3212 i k)

private theorem ec81416_4995_1_3228 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2307 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1249 ec81416_4995_1_1191) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3120 D c i k ec81416_4995_1_1191 (ec81416_4995_1_2307 i) (ec81416_4995_1_3086 D c i k) (ec81416_4995_1_3185 D c i k)

private theorem ec81416_4995_1_3229 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_1191 (ec81416_4995_1_3086 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_1191 (ec81416_4995_1_2307 i) (ec81416_4995_1_3086 D c i k) (ec81416_4995_1_3185 D c i k)

private theorem ec81416_4995_1_3230 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)) (ec81416_4995_1_2235 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1113 ec81416_4995_1_992) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3024 D c i k ec81416_4995_1_992 (ec81416_4995_1_2235 k) (ec81416_4995_1_2977 D c i k) (ec81416_4995_1_3203 D c i k)

private theorem ec81416_4995_1_3231 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_992 (ec81416_4995_1_2977 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_992 (ec81416_4995_1_2235 k) (ec81416_4995_1_2977 D c i k) (ec81416_4995_1_3203 D c i k)

private theorem ec81416_4995_1_3232 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_37 ec81416_4995_1_441 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2833 D c i k ec81416_4995_1_37 (ec81416_4995_1_2353 i k) ec81416_4995_1_441 (ec81416_4995_1_3218 D c i k)

private theorem ec81416_4995_1_3236 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_748 (ec81416_4995_1_2854 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_748 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2854 D c i k) (ec81416_4995_1_3213 D c i k)

private theorem ec81416_4995_1_3237 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_743 (ec81416_4995_1_2855 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_743 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2855 D c i k) (ec81416_4995_1_3214 D c i k)

private theorem ec81416_4995_1_3238 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_235 (ec81416_4995_1_2495 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2890 i k ec81416_4995_1_235 (ec81416_4995_1_2281 i) (ec81416_4995_1_2495 i k) (ec81416_4995_1_3224 i k)

private theorem ec81416_4995_1_3239 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2831 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 329848979468800)) (ec81416_4995_1_3232 D c i k)

private theorem ec81416_4995_1_3243 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2253 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2316 c i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_172 (ec81416_4995_1_2253 i) (ec81416_4995_1_2316 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) (ec81416_4995_1_3042 D c i genericMarker) (ec81416_4995_1_2455 i)) (ec81416_4995_1_312 (ec81416_4995_1_2518 c i k) (Nat.add ec81416_4995_1_1088 ec81416_4995_1_596) (ec81416_4995_1_2253 i) (ec81416_4995_1_2316 c i k) ec81416_4995_1_533 ec81416_4995_1_338 (ec81416_4995_1_2794 c i k) (ec81416_4995_1_3001 c i k) (nat_lit 0) ((by decide +kernel)) Bool.false (ec81416_4995_1_2573 c i k ec81416_4995_1_1088 ec81416_4995_1_596 Bool.false Bool.false (ec81416_4995_1_3161 c i k) (ec81416_4995_1_2554 c i k (ec81416_4995_1_2244 c k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_432 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2529 c i k) (ec81416_4995_1_2223 c k) ec81416_4995_1_432 (ec81416_4995_1_2924 c i k)) (ec81416_4995_1_2566 c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4) ec81416_4995_1_85 (ec81416_4995_1_2292 c k) (Nat.add (nat_lit 0) ec81416_4995_1_111) (ec81416_4995_1_2244 c k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_85 (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec81416_4995_1_85 (ec81416_4995_1_2292 c k) (nat_lit 1) (ec81416_4995_1_2223 c k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec81416_4995_1_2354 c k)) (ec81416_4995_1_2364 c k) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2338 c k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2223 c k) (nat_lit 0) ec81416_4995_1_111 (ec81416_4995_1_2364 c k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec81416_4995_1_85 (ec81416_4995_1_2292 c k) (nat_lit 1) (ec81416_4995_1_2223 c k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec81416_4995_1_2354 c k)) (ec81416_4995_1_2355 c hc k a))))))

private theorem ec81416_4995_1_3248 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_139 (ec81416_4995_1_2433 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2890 i k ec81416_4995_1_139 ec81416_4995_1_763 (ec81416_4995_1_2433 i k) (ec81416_4995_1_3238 i k)

private theorem ec81416_4995_1_3249 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_204 (ec81416_4995_1_2480 i) (Nat.add ec81416_4995_1_358 ec81416_4995_1_749) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2302 i) (nat_lit 0) ec81416_4995_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2493 i)) (ec81416_4995_1_2488 i ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2493 i) ec81416_4995_1_358 ec81416_4995_1_749 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2493 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2281 i) (nat_lit 0) ec81416_4995_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2493 i)) (ec81416_4995_1_2491 i (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2763 i)) (ec81416_4995_1_3199 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2493 i) (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_229 ec81416_4995_1_483 (ec81416_4995_1_2488 i (nat_lit 1) (ec81416_4995_1_2281 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2763 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2493 i) (ec81416_4995_1_2302 i) ec81416_4995_1_322 (nat_lit 2) (ec81416_4995_1_2491 i ec81416_4995_1_12 (ec81416_4995_1_2302 i) (ec81416_4995_1_2336 i) (ec81416_4995_1_2486 i))) (ec81416_4995_1_2651 i)))

private theorem ec81416_4995_1_3253 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_952 (ec81416_4995_1_2970 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_952 (ec81416_4995_1_50 c) (ec81416_4995_1_2970 D c i k) (ec81416_4995_1_3231 D c i k)

private theorem ec81416_4995_1_3254 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_696 (ec81416_4995_1_2786 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_696 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2786 c i k) (ec81416_4995_1_3236 D c i k)

private theorem ec81416_4995_1_3255 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_674 (ec81416_4995_1_2788 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_674 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2788 c i k) (ec81416_4995_1_3237 D c i k)

private theorem ec81416_4995_1_3256 :
    ∀ (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) ec81416_4995_1_73 (ec81416_4995_1_2365 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2890 i k ec81416_4995_1_73 ec81416_4995_1_153 (ec81416_4995_1_2365 i k) (ec81416_4995_1_3248 i k)

private theorem ec81416_4995_1_3257 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_765 ec81416_4995_1_73) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2895 i k ec81416_4995_1_73 ec81416_4995_1_153 (ec81416_4995_1_2365 i k) (ec81416_4995_1_3248 i k)

private theorem ec81416_4995_1_3258 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1104 (ec81416_4995_1_3045 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1104 (ec81416_4995_1_2278 i) (ec81416_4995_1_3045 D c i k) (ec81416_4995_1_3221 D c i k)

private theorem ec81416_4995_1_3261 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_1148 (ec81416_4995_1_3067 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_1148 (ec81416_4995_1_2278 i) (ec81416_4995_1_3067 D c i k) (ec81416_4995_1_3229 D c i k)

private theorem ec81416_4995_1_3267 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_658 (ec81416_4995_1_2743 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_658 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2743 i) (ec81416_4995_1_3255 D c i k)

private theorem ec81416_4995_1_3268 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_668 (ec81416_4995_1_2741 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_668 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2741 i) (ec81416_4995_1_3254 D c i k)

private theorem ec81416_4995_1_3270 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_901 (ec81416_4995_1_2961 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_901 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2961 D c i k) (ec81416_4995_1_3253 D c i k)

private theorem ec81416_4995_1_3271 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_535 (ec81416_4995_1_2717 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_535 (ec81416_4995_1_2272 i) (ec81416_4995_1_2717 i) (ec81416_4995_1_3268 D c i k)

private theorem ec81416_4995_1_3272 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_576 (ec81416_4995_1_2715 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_576 (ec81416_4995_1_2272 i) (ec81416_4995_1_2715 i) (ec81416_4995_1_3267 D c i k)

private theorem ec81416_4995_1_3274 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1075 (ec81416_4995_1_3041 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1075 (ec81416_4995_1_2235 k) (ec81416_4995_1_3041 D c i k) (ec81416_4995_1_3258 D c i k)

private theorem ec81416_4995_1_3276 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_1130 (ec81416_4995_1_3052 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_1130 (ec81416_4995_1_2235 k) (ec81416_4995_1_3052 D c i k) (ec81416_4995_1_3261 D c i k)

private theorem ec81416_4995_1_3278 :
    ∀ (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2300 i) (ec81416_4995_1_2321 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_1156 ec81416_4995_1_995) Bool.true :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2902 i k (ec81416_4995_1_2300 i) (ec81416_4995_1_2321 i k) ec81416_4995_1_1156 ec81416_4995_1_995 (ec81416_4995_1_2901 i k (ec81416_4995_1_2272 i) ec81416_4995_1_1108 (nat_lit 256) (ec81416_4995_1_2896 i k ec81416_4995_1_653 (ec81416_4995_1_2272 i) (ec81416_4995_1_2777 i k) (ec81416_4995_1_3166 i k))) (ec81416_4995_1_2895 i k ec81416_4995_1_298 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2642 i k) (ec81416_4995_1_3212 i k))

private theorem ec81416_4995_1_3283 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_837 (ec81416_4995_1_2949 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_837 (ec81416_4995_1_2252 k) (ec81416_4995_1_2949 D c i k) (ec81416_4995_1_3270 D c i k)

private theorem ec81416_4995_1_3284 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_438 (ec81416_4995_1_2663 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_438 (ec81416_4995_1_2265 i) (ec81416_4995_1_2663 i) (ec81416_4995_1_3272 D c i k)

private theorem ec81416_4995_1_3285 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_424 (ec81416_4995_1_2669 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_424 (ec81416_4995_1_2265 i) (ec81416_4995_1_2669 i) (ec81416_4995_1_3271 D c i k)

private theorem ec81416_4995_1_3286 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2278 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2316 c i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_2294 i (ec81416_4995_1_2316 c i k) (ec81416_4995_1_3042 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec81416_4995_1_320 (ec81416_4995_1_2668 c i k) (Nat.add ec81416_4995_1_1262 ec81416_4995_1_1265) (ec81416_4995_1_2278 i) (ec81416_4995_1_2316 c i k) (ec81416_4995_1_402 (nat_lit 1)) (ec81416_4995_1_397 ec81416_4995_1_28) (ec81416_4995_1_2681 c i k (nat_lit 1) (ec81416_4995_1_2278 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_4995_1_3108 c i k)) (ec81416_4995_1_2682 c i k ec81416_4995_1_28 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2334 i) (ec81416_4995_1_3019 c i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2684 c i k ec81416_4995_1_1262 ec81416_4995_1_1265 Bool.false Bool.true (ec81416_4995_1_2683 c i k (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_1047 ec81416_4995_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2677 c i k) (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_666 ec81416_4995_1_690 (ec81416_4995_1_2682 c i k ec81416_4995_1_112 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2494 c i k) (ec81416_4995_1_2912 c i k)) (ec81416_4995_1_2682 c i k ec81416_4995_1_188 (ec81416_4995_1_2253 i) (ec81416_4995_1_2562 c i k) (ec81416_4995_1_2678 c i k))) (ec81416_4995_1_2681 c i k ec81416_4995_1_28 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2334 i) (ec81416_4995_1_3019 c i k)) (ec81416_4995_1_2318 c i k)) (ec81416_4995_1_2684 c i k ec81416_4995_1_942 ec81416_4995_1_703 Bool.false Bool.true (ec81416_4995_1_2683 c i k (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) ec81416_4995_1_508 ec81416_4995_1_704 (ec81416_4995_1_2682 c i k (nat_lit 1) (ec81416_4995_1_2278 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_4995_1_3108 c i k)) (ec81416_4995_1_2681 c i k ec81416_4995_1_188 (ec81416_4995_1_2253 i) (ec81416_4995_1_2562 c i k) (ec81416_4995_1_2678 c i k)) (ec81416_4995_1_2263 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2677 c i k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2223 c k) (nat_lit 0) ec81416_4995_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2677 c i k)) (ec81416_4995_1_2681 c i k ec81416_4995_1_112 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2494 c i k) (ec81416_4995_1_2912 c i k)) (ec81416_4995_1_2355 c hc k a)))))

private theorem ec81416_4995_1_3288 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_349 (ec81416_4995_1_2515 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_349 (ec81416_4995_1_2279 i) (ec81416_4995_1_2515 i) (ec81416_4995_1_3285 D c i k)

private theorem ec81416_4995_1_3289 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_310 (ec81416_4995_1_2516 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_310 (ec81416_4995_1_2279 i) (ec81416_4995_1_2516 i) (ec81416_4995_1_3284 D c i k)

private theorem ec81416_4995_1_3290 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_1042 (ec81416_4995_1_3021 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_1042 (ec81416_4995_1_50 c) (ec81416_4995_1_3021 D c i k) (ec81416_4995_1_3274 D c i k)

private theorem ec81416_4995_1_3292 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_822 (ec81416_4995_1_2913 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_822 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2913 D c i k) (ec81416_4995_1_3283 D c i k)

private theorem ec81416_4995_1_3294 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_1062 (ec81416_4995_1_3044 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_1062 (ec81416_4995_1_50 c) (ec81416_4995_1_3044 D c i k) (ec81416_4995_1_3276 D c i k)

private theorem ec81416_4995_1_3295 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_212 (ec81416_4995_1_2345 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_212 (ec81416_4995_1_2297 i) (ec81416_4995_1_2345 i) (ec81416_4995_1_3289 D c i k)

private theorem ec81416_4995_1_3296 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_179 (ec81416_4995_1_2352 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_179 (ec81416_4995_1_2297 i) (ec81416_4995_1_2352 i) (ec81416_4995_1_3288 D c i k)

private theorem ec81416_4995_1_3298 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_98 ec81416_4995_1_1102 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_98 (ec81416_4995_1_2281 i) ec81416_4995_1_1102 (ec81416_4995_1_3296 D c i k)

private theorem ec81416_4995_1_3299 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_131 ec81416_4995_1_1111 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_131 (ec81416_4995_1_2281 i) ec81416_4995_1_1111 (ec81416_4995_1_3295 D c i k)

private theorem ec81416_4995_1_3300 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_1952 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_1511 ec81416_4995_1_1952) (Bool.or Bool.false Bool.true) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2900 i k ec81416_4995_1_1511 ec81416_4995_1_1952 Bool.false Bool.true (ec81416_4995_1_2903 i k ec81416_4995_1_1487 Bool.false (nat_lit 2359) (ec81416_4995_1_2899 i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) ec81416_4995_1_946 ec81416_4995_1_1013 (ec81416_4995_1_2896 i k ec81416_4995_1_235 (ec81416_4995_1_2281 i) (ec81416_4995_1_2495 i k) (ec81416_4995_1_3224 i k)) (ec81416_4995_1_2895 i k ec81416_4995_1_469 (ec81416_4995_1_2297 i) (ec81416_4995_1_2720 i k) (ec81416_4995_1_3200 i k)) (ec81416_4995_1_2821 i)))

private theorem ec81416_4995_1_3301 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_775 (ec81416_4995_1_2878 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_775 (ec81416_4995_1_2253 i) (ec81416_4995_1_2878 D c i k) (ec81416_4995_1_3292 D c i k)

private theorem ec81416_4995_1_3303 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_984 (ec81416_4995_1_3015 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_984 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3015 D c i k) (ec81416_4995_1_3290 D c i k)

private theorem ec81416_4995_1_3304 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_17 ec81416_4995_1_499 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2989 D c i k ec81416_4995_1_17 ec81416_4995_1_763 ec81416_4995_1_499 (ec81416_4995_1_3298 D c i k)

private theorem ec81416_4995_1_3305 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_75 ec81416_4995_1_459 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2992 D c i k ec81416_4995_1_75 ec81416_4995_1_763 ec81416_4995_1_459 (ec81416_4995_1_3299 D c i k)

private theorem ec81416_4995_1_3306 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_1040 (ec81416_4995_1_3037 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_1040 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3037 D c i k) (ec81416_4995_1_3294 D c i k)

private theorem ec81416_4995_1_3309 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_909 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2990 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820652800)) (ec81416_4995_1_3304 D c i k)

private theorem ec81416_4995_1_3310 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_900 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2987 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820650400)) (ec81416_4995_1_3305 D c i k)

private theorem ec81416_4995_1_3311 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_729 (ec81416_4995_1_2865 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_729 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2865 D c i k) (ec81416_4995_1_3301 D c i k)

private theorem ec81416_4995_1_3313 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_945 (ec81416_4995_1_3010 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_945 (ec81416_4995_1_2252 k) (ec81416_4995_1_3010 D c i k) (ec81416_4995_1_3303 D c i k)

private theorem ec81416_4995_1_3315 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_685 (ec81416_4995_1_2817 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_685 (ec81416_4995_1_2272 i) (ec81416_4995_1_2817 D c i k) (ec81416_4995_1_3311 D c i k)

private theorem ec81416_4995_1_3316 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)) (ec81416_4995_1_2272 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1113 ec81416_4995_1_685) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3024 D c i k ec81416_4995_1_685 (ec81416_4995_1_2272 i) (ec81416_4995_1_2817 D c i k) (ec81416_4995_1_3311 D c i k)

private theorem ec81416_4995_1_3318 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_1001 (ec81416_4995_1_3017 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_1001 (ec81416_4995_1_2252 k) (ec81416_4995_1_3017 D c i k) (ec81416_4995_1_3306 D c i k)

private theorem ec81416_4995_1_3321 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_665 (ec81416_4995_1_2793 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_665 (ec81416_4995_1_2265 i) (ec81416_4995_1_2793 D c i k) (ec81416_4995_1_3315 D c i k)

private theorem ec81416_4995_1_3322 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_899 (ec81416_4995_1_2976 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_899 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2976 D c i k) (ec81416_4995_1_3313 D c i k)

private theorem ec81416_4995_1_3326 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_938 (ec81416_4995_1_3007 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_938 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_3007 D c i k) (ec81416_4995_1_3318 D c i k)

private theorem ec81416_4995_1_3328 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_2058 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_1965 ec81416_4995_1_2058) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2900 i k ec81416_4995_1_1965 ec81416_4995_1_2058 Bool.false Bool.true (ec81416_4995_1_2900 i k ec81416_4995_1_1581 ec81416_4995_1_1649 Bool.false Bool.false (ec81416_4995_1_2903 i k ec81416_4995_1_1558 Bool.false (nat_lit 2359) (ec81416_4995_1_2899 i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) ec81416_4995_1_1010 ec81416_4995_1_1080 (ec81416_4995_1_2896 i k ec81416_4995_1_469 (ec81416_4995_1_2297 i) (ec81416_4995_1_2720 i k) (ec81416_4995_1_3200 i k)) (ec81416_4995_1_2895 i k ec81416_4995_1_546 (ec81416_4995_1_2279 i) (ec81416_4995_1_2750 i k) (ec81416_4995_1_3178 i k)) (ec81416_4995_1_2393 i))) (ec81416_4995_1_2903 i k ec81416_4995_1_1634 Bool.false (nat_lit 1179) (ec81416_4995_1_2899 i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) ec81416_4995_1_1147 ec81416_4995_1_1106 (ec81416_4995_1_2896 i k ec81416_4995_1_688 (ec81416_4995_1_2265 i) (ec81416_4995_1_2805 i k) (ec81416_4995_1_3151 i k)) (ec81416_4995_1_3179 i k) (ec81416_4995_1_2789 D c i genericMarker))))

private theorem ec81416_4995_1_3329 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_612 (ec81416_4995_1_2760 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_612 (ec81416_4995_1_2279 i) (ec81416_4995_1_2760 D c i k) (ec81416_4995_1_3321 D c i k)

private theorem ec81416_4995_1_3330 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_864 (ec81416_4995_1_2966 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_864 (ec81416_4995_1_2253 i) (ec81416_4995_1_2966 D c i k) (ec81416_4995_1_3322 D c i k)

private theorem ec81416_4995_1_3333 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_490 (ec81416_4995_1_2737 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_490 (ec81416_4995_1_2297 i) (ec81416_4995_1_2737 D c i k) (ec81416_4995_1_3329 D c i k)

private theorem ec81416_4995_1_3334 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)) (Nat.add ec81416_4995_1_2123 ec81416_4995_1_2135) Bool.true → @LT.lt Real Real.instLT (ec81416_4995_1_2288 i) (ec81416_4995_1_2276 i k) :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k) (Nat.add ec81416_4995_1_2123 ec81416_4995_1_2135) (ec81416_4995_1_2288 i) (ec81416_4995_1_2276 i k) (Nat.add ec81416_4995_1_1106 ec81416_4995_1_930) (ec81416_4995_1_787 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2889 i k) (ec81416_4995_1_2272 i) ec81416_4995_1_827 ec81416_4995_1_1106 ec81416_4995_1_930 (ec81416_4995_1_3179 i k) (ec81416_4995_1_2898 i k ec81416_4995_1_763 ec81416_4995_1_886 (nat_lit 1) (ec81416_4995_1_2895 i k ec81416_4995_1_139 ec81416_4995_1_763 (ec81416_4995_1_2433 i k) (ec81416_4995_1_3238 i k)))) (ec81416_4995_1_2896 i k (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348274528111636334567940)) (ec81416_4995_1_3256 i k)) (nat_lit 99) ((by decide +kernel))

private theorem ec81416_4995_1_3336 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_892 (ec81416_4995_1_2973 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_892 (ec81416_4995_1_2277 i) (ec81416_4995_1_2973 D c i k) (ec81416_4995_1_3326 D c i k)

private theorem ec81416_4995_1_3340 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_385 (ec81416_4995_1_2718 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_385 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2718 D c i k) (ec81416_4995_1_3333 D c i k)

private theorem ec81416_4995_1_3341 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_794 (ec81416_4995_1_2957 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_794 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2957 D c i k) (ec81416_4995_1_3330 D c i k)

private theorem ec81416_4995_1_3343 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_196 (ec81416_4995_1_2545 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_196 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2545 c i k) (ec81416_4995_1_3340 D c i k)

private theorem ec81416_4995_1_3345 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_860 (ec81416_4995_1_2965 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_860 (ec81416_4995_1_2253 i) (ec81416_4995_1_2965 D c i k) (ec81416_4995_1_3336 D c i k)

private theorem ec81416_4995_1_3347 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_784 (ec81416_4995_1_2911 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_784 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2911 D c i k) (ec81416_4995_1_3341 D c i k)

private theorem ec81416_4995_1_3348 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_119 (ec81416_4995_1_2381 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_119 (ec81416_4995_1_2281 i) (ec81416_4995_1_2381 c i k) (ec81416_4995_1_3343 D c i k)

private theorem ec81416_4995_1_3351 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) ec81416_4995_1_54 ec81416_4995_1_522 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3026 D c i k ec81416_4995_1_54 (ec81416_4995_1_2316 c i k) ec81416_4995_1_522 (ec81416_4995_1_3348 D c i k)

private theorem ec81416_4995_1_3354 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_803 (ec81416_4995_1_2956 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_803 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2956 D c i k) (ec81416_4995_1_3345 D c i k)

private theorem ec81416_4995_1_3356 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_746 (ec81416_4995_1_2868 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_746 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2868 D c i k) (ec81416_4995_1_3347 D c i k)

private theorem ec81416_4995_1_3357 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1113 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3024 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 309475269940474150144441240)) (ec81416_4995_1_3351 D c i k)

private theorem ec81416_4995_1_3360 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 264) ec81416_4995_1_226 (ec81416_4995_1_2553 i k) (Nat.add ec81416_4995_1_551 ec81416_4995_1_1408) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) (nat_lit 0) (ec81416_4995_1_283 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2601 i k)) (ec81416_4995_1_2615 i k (nat_lit 1) (ec81416_4995_1_2353 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_4995_1_2960 i k)) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2626 i k ec81416_4995_1_551 ec81416_4995_1_1408 Bool.false Bool.true (ec81416_4995_1_2633 i k ec81416_4995_1_273 (nat_lit 0) ec81416_4995_1_514 (ec81416_4995_1_2630 i k) (ec81416_4995_1_2616 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)) ec81416_4995_1_524) (ec81416_4995_1_2626 i k ec81416_4995_1_717 ec81416_4995_1_1119 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2601 i k) ec81416_4995_1_648 Bool.false (nat_lit 63) (ec81416_4995_1_2633 i k ec81416_4995_1_763 (nat_lit 0) ec81416_4995_1_601 (ec81416_4995_1_2630 i k) (ec81416_4995_1_2616 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)) ec81416_4995_1_2206)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2601 i k) ec81416_4995_1_1008 (ec81416_4995_1_2353 i k) ec81416_4995_1_910 ec81416_4995_1_382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2601 i k) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_478 ec81416_4995_1_635 (ec81416_4995_1_2615 i k ec81416_4995_1_42 ec81416_4995_1_273 (ec81416_4995_1_2438 i k) (ec81416_4995_1_2811 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2601 i k) ec81416_4995_1_763 ec81416_4995_1_553 (nat_lit 64) (ec81416_4995_1_2615 i k ec81416_4995_1_138 ec81416_4995_1_763 (ec81416_4995_1_2504 i k) (ec81416_4995_1_2605 i k)))) (ec81416_4995_1_2616 i k (nat_lit 1) (ec81416_4995_1_2353 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec81416_4995_1_2960 i k)) (ec81416_4995_1_92 (nat_lit 64) (nat_lit 0) ec81416_4995_1_153 (ec81416_4995_1_2321 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129284) ec81416_4995_1_124 (ec81416_4995_1_2379 i k) (Nat.add ec81416_4995_1_733 ec81416_4995_1_531) ec81416_4995_1_261 (ec81416_4995_1_2321 i k) (Nat.mul (nat_lit 18446744073709551616) ec81416_4995_1_227) (ec81416_4995_1_168 ec81416_4995_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2424 i k) ec81416_4995_1_153 ec81416_4995_1_227 (nat_lit 18446744073709551616) (ec81416_4995_1_2775 i k)) (ec81416_4995_1_2439 i k ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2424 i k) ec81416_4995_1_733 ec81416_4995_1_531 Bool.true Bool.true (ec81416_4995_1_2441 i k ec81416_4995_1_262 (ec81416_4995_1_2321 i k) ec81416_4995_1_372 ec81416_4995_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2424 i k) ec81416_4995_1_153 ec81416_4995_1_230 (nat_lit 368934881474191032320) (ec81416_4995_1_2439 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284)) (ec81416_4995_1_2725 i k))) (ec81416_4995_1_2419 i k ec81416_4995_1_87 (ec81416_4995_1_2321 i k) ec81416_4995_1_413 (ec81416_4995_1_2431 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129364) ec81416_4995_1_211 (ec81416_4995_1_2540 i k) (Nat.add ec81416_4995_1_871 ec81416_4995_1_887) ec81416_4995_1_262 (ec81416_4995_1_2321 i k) (Nat.mul (nat_lit 368934881474191032320) ec81416_4995_1_391) (ec81416_4995_1_279 ec81416_4995_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2597 i k) ec81416_4995_1_153 ec81416_4995_1_391 (nat_lit 368934881474191032320) (ec81416_4995_1_2591 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec81416_4995_1_2929 i k))) (ec81416_4995_1_2588 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2597 i k) ec81416_4995_1_871 ec81416_4995_1_887 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2597 i k) ec81416_4995_1_801 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2597 i k) ec81416_4995_1_261 (ec81416_4995_1_2276 i k) ec81416_4995_1_443 ec81416_4995_1_523 (ec81416_4995_1_2612 i k ec81416_4995_1_153 ec81416_4995_1_306 (nat_lit 18446744073709551616) (ec81416_4995_1_2588 i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec81416_4995_1_2929 i k))) (ec81416_4995_1_2591 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4995_1_261 (ec81416_4995_1_2272 i) (ec81416_4995_1_2276 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2272 i) ec81416_4995_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2272 i) ec81416_4995_1_261) (ec81416_4995_1_2299 i) ec81416_4995_1_1008 (ec81416_4995_1_159 (ec81416_4995_1_2272 i) ec81416_4995_1_153 (ec81416_4995_1_2756 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec81416_4995_1_357 (ec81416_4995_1_2369 i) (Nat.add ec81416_4995_1_1380 ec81416_4995_1_1354) ec81416_4995_1_1008 (ec81416_4995_1_2299 i) (Nat.add ec81416_4995_1_578 ec81416_4995_1_705) (ec81416_4995_1_393 ec81416_4995_1_242) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2417 i) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_578 ec81416_4995_1_705 (ec81416_4995_1_2415 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)) (ec81416_4995_1_2432 i ec81416_4995_1_763 ec81416_4995_1_627 (nat_lit 64) (ec81416_4995_1_2415 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i)))) (ec81416_4995_1_2404 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)) (nat_lit 9) ((by decide +kernel)) (ec81416_4995_1_2428 i ec81416_4995_1_1380 ec81416_4995_1_1354 Bool.true Bool.true (ec81416_4995_1_2428 i ec81416_4995_1_720 ec81416_4995_1_1052 Bool.false Bool.true (ec81416_4995_1_2436 i ec81416_4995_1_656 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2417 i) ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_580 (nat_lit 0) (ec81416_4995_1_2404 i ec81416_4995_1_72 ec81416_4995_1_273 ec81416_4995_1_512 (ec81416_4995_1_2759 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2417 i)) ec81416_4995_1_529)) (ec81416_4995_1_2436 i ec81416_4995_1_974 Bool.true (nat_lit 63) (ec81416_4995_1_2435 i ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_697 ec81416_4995_1_560 (ec81416_4995_1_2427 i ec81416_4995_1_763 ec81416_4995_1_621 (nat_lit 10) (ec81416_4995_1_2404 i ec81416_4995_1_143 ec81416_4995_1_763 ec81416_4995_1_828 (ec81416_4995_1_2711 i))) (ec81416_4995_1_2432 i ec81416_4995_1_153 ec81416_4995_1_415 (nat_lit 7) (ec81416_4995_1_2897 i)) ec81416_4995_1_2203))) (ec81416_4995_1_2428 i ec81416_4995_1_1048 ec81416_4995_1_671 Bool.true Bool.true (ec81416_4995_1_2436 i ec81416_4995_1_1005 Bool.true (nat_lit 9) (ec81416_4995_1_2435 i ec81416_4995_1_256 (ec81416_4995_1_2299 i) ec81416_4995_1_614 ec81416_4995_1_694 (ec81416_4995_1_2427 i ec81416_4995_1_153 ec81416_4995_1_511 (nat_lit 2097152) (ec81416_4995_1_2404 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4995_1_2812 i))) (ec81416_4995_1_2415 i ec81416_4995_1_242 (ec81416_4995_1_2299 i) ec81416_4995_1_1362 (ec81416_4995_1_2416 i)) (ec81416_4995_1_3091 D c i genericMarker))) (ec81416_4995_1_2436 i ec81416_4995_1_613 Bool.true (nat_lit 20971071) (ec81416_4995_1_2435 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2417 i)) (ec81416_4995_1_2897 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))) (ec81416_4995_1_2257 i (ec81416_4995_1_2259 i k) (ec81416_4995_1_2728 D c i genericMarker) (ec81416_4995_1_312 (ec81416_4995_1_2409 i k) (Nat.add ec81416_4995_1_1079 ec81416_4995_1_516) (ec81416_4995_1_2245 i) (ec81416_4995_1_2259 i k) ec81416_4995_1_432 ec81416_4995_1_588 (ec81416_4995_1_2806 i k) (ec81416_4995_1_2740 i k) (nat_lit 0) ((by decide +kernel)) Bool.false (ec81416_4995_1_2450 i k ec81416_4995_1_1079 ec81416_4995_1_516 Bool.false Bool.false (ec81416_4995_1_3149 i k) (ec81416_4995_1_2445 i k (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_353 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2429 i k) k ec81416_4995_1_353 (ec81416_4995_1_2873 i k)) (ec81416_4995_1_2444 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec81416_4995_1_127 (ec81416_4995_1_2261 k) (Nat.add ec81416_4995_1_712 ec81416_4995_1_315) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_151 ec81416_4995_1_52) (nat_lit 0) (ec81416_4995_1_2289 k ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)) (ec81416_4995_1_2315 k) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2303 k) ec81416_4995_1_712 ec81416_4995_1_315 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2303 k) ec81416_4995_1_153 k ec81416_4995_1_197 ec81416_4995_1_355 (ec81416_4995_1_2289 k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec81416_4995_1_2478 k)) (ec81416_4995_1_2296 k ec81416_4995_1_52 k ec81416_4995_1_447 (ec81416_4995_1_2291 k)) a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2303 k) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_215 (ec81416_4995_1_2315 k) (ec81416_4995_1_2296 k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec81416_4995_1_2478 k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2597 i k) (ec81416_4995_1_2320 i k) (ec81416_4995_1_2321 i k) ec81416_4995_1_604 ec81416_4995_1_545 (ec81416_4995_1_2612 i k (ec81416_4995_1_2276 i k) ec81416_4995_1_454 (nat_lit 20) (ec81416_4995_1_2588 i k ec81416_4995_1_21 (ec81416_4995_1_2276 i k) ec81416_4995_1_496 (ec81416_4995_1_2809 i k))) (ec81416_4995_1_2591 i k ec81416_4995_1_121 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2350 i k) (ec81416_4995_1_2590 i k)) (ec81416_4995_1_2376 i k))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2424 i k) ec81416_4995_1_303 Bool.true (nat_lit 350488137400481480703) (ec81416_4995_1_2441 i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2424 i k)) (ec81416_4995_1_2775 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

private theorem ec81416_4995_1_3361 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2353 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2353 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4995_1_2353 i k)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2353 i k) (ec81416_4995_1_3360 D c i genericMarker k a))

private theorem ec81416_4995_1_3364 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_767 (ec81416_4995_1_2909 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_767 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2909 D c i k) (ec81416_4995_1_3354 D c i k)

private theorem ec81416_4995_1_3366 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_676 (ec81416_4995_1_2818 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_676 (ec81416_4995_1_2272 i) (ec81416_4995_1_2818 D c i k) (ec81416_4995_1_3356 D c i k)

private theorem ec81416_4995_1_3369 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_750 (ec81416_4995_1_2869 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_750 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2869 D c i k) (ec81416_4995_1_3364 D c i k)

private theorem ec81416_4995_1_3370 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_636 (ec81416_4995_1_2797 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_636 (ec81416_4995_1_2265 i) (ec81416_4995_1_2797 D c i k) (ec81416_4995_1_3366 D c i k)

private theorem ec81416_4995_1_3374 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_591 (ec81416_4995_1_2761 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_591 (ec81416_4995_1_2279 i) (ec81416_4995_1_2761 D c i k) (ec81416_4995_1_3370 D c i k)

private theorem ec81416_4995_1_3376 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_687 (ec81416_4995_1_2815 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_687 (ec81416_4995_1_2272 i) (ec81416_4995_1_2815 D c i k) (ec81416_4995_1_3369 D c i k)

private theorem ec81416_4995_1_3377 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_491 (ec81416_4995_1_2738 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_491 (ec81416_4995_1_2297 i) (ec81416_4995_1_2738 D c i k) (ec81416_4995_1_3374 D c i k)

private theorem ec81416_4995_1_3379 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_641 (ec81416_4995_1_2796 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_641 (ec81416_4995_1_2265 i) (ec81416_4995_1_2796 D c i k) (ec81416_4995_1_3376 D c i k)

private theorem ec81416_4995_1_3380 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_389 (ec81416_4995_1_2714 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_389 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2714 D c i k) (ec81416_4995_1_3377 D c i k)

private theorem ec81416_4995_1_3382 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_581 (ec81416_4995_1_2758 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_581 (ec81416_4995_1_2279 i) (ec81416_4995_1_2758 D c i k) (ec81416_4995_1_3379 D c i k)

private theorem ec81416_4995_1_3383 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_183 (ec81416_4995_1_2542 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_183 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2542 c i k) (ec81416_4995_1_3380 D c i k)

private theorem ec81416_4995_1_3384 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (ec81416_4995_1_2399 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1208 ec81416_4995_1_183) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3094 D c i k ec81416_4995_1_183 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2542 c i k) (ec81416_4995_1_3380 D c i k)

private theorem ec81416_4995_1_3386 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_507 (ec81416_4995_1_2735 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_507 (ec81416_4995_1_2297 i) (ec81416_4995_1_2735 D c i k) (ec81416_4995_1_3382 D c i k)

private theorem ec81416_4995_1_3387 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_114 (ec81416_4995_1_2392 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_114 (ec81416_4995_1_2281 i) (ec81416_4995_1_2392 c i k) (ec81416_4995_1_3383 D c i k)

private theorem ec81416_4995_1_3388 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_297 (ec81416_4995_1_2712 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_297 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2712 D c i k) (ec81416_4995_1_3386 D c i k)

private theorem ec81416_4995_1_3390 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) ec81416_4995_1_55 ec81416_4995_1_497 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3096 D c i k ec81416_4995_1_55 (ec81416_4995_1_2316 c i k) ec81416_4995_1_497 (ec81416_4995_1_3387 D c i k)

private theorem ec81416_4995_1_3392 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_220 (ec81416_4995_1_2532 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_220 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2532 c i k) (ec81416_4995_1_3388 D c i k)

private theorem ec81416_4995_1_3394 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) (ec81416_4995_1_2399 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1249 ec81416_4995_1_220) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3115 D c i k ec81416_4995_1_220 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2532 c i k) (ec81416_4995_1_3388 D c i k)

private theorem ec81416_4995_1_3395 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1208 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3094 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650599933081496592238772516)) (ec81416_4995_1_3390 D c i k)

private theorem ec81416_4995_1_3397 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_132 (ec81416_4995_1_2342 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_132 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2342 i) (ec81416_4995_1_3392 D c i k)

private theorem ec81416_4995_1_3398 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_153) (Nat.mul (nat_lit 1048576) ec81416_4995_1_1245) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3101 D c i k ec81416_4995_1_153 ec81416_4995_1_1245 (nat_lit 1048576) (ec81416_4995_1_3395 D c i k)

private theorem ec81416_4995_1_3399 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_255 (ec81416_4995_1_2366 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (Nat.add ec81416_4995_1_1097 ec81416_4995_1_1700) ec81416_4995_1_255 (ec81416_4995_1_2366 i) (Nat.mul (nat_lit 10485753) ec81416_4995_1_572) (Nat.mul (nat_lit 5) ec81416_4995_1_462) (ec81416_4995_1_2716 i (nat_lit 10485753) (ec81416_4995_1_3142 i)) (ec81416_4995_1_2706 i (ec81416_4995_1_2335 i) ec81416_4995_1_462 (nat_lit 5) (ec81416_4995_1_2700 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i))) (nat_lit 19) ((by decide +kernel)) (ec81416_4995_1_2709 i ec81416_4995_1_1097 ec81416_4995_1_1700 Bool.true Bool.true (ec81416_4995_1_2708 i ec81416_4995_1_1026 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_281 (ec81416_4995_1_2337 i) ec81416_4995_1_664 ec81416_4995_1_699 (ec81416_4995_1_2706 i ec81416_4995_1_153 ec81416_4995_1_595 (nat_lit 20971513) (ec81416_4995_1_2700 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i))) (ec81416_4995_1_2707 i (ec81416_4995_1_2314 i) ec81416_4995_1_663 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (Nat.add ec81416_4995_1_845 ec81416_4995_1_914) ec81416_4995_1_281 (ec81416_4995_1_2337 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_373) (Nat.mul (nat_lit 10) ec81416_4995_1_609) (ec81416_4995_1_2639 i ec81416_4995_1_153 ec81416_4995_1_373 (nat_lit 20971513) (ec81416_4995_1_2618 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2635 i (ec81416_4995_1_2314 i) ec81416_4995_1_609 (nat_lit 10) (ec81416_4995_1_2631 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2621 i) ec81416_4995_1_845 ec81416_4995_1_914 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2621 i) ec81416_4995_1_281 (ec81416_4995_1_2339 i) ec81416_4995_1_463 ec81416_4995_1_550 (ec81416_4995_1_2635 i ec81416_4995_1_153 ec81416_4995_1_323 (nat_lit 20971513) (ec81416_4995_1_2631 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2639 i (ec81416_4995_1_2311 i) ec81416_4995_1_425 (nat_lit 10) (ec81416_4995_1_2618 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (Nat.add ec81416_4995_1_1053 ec81416_4995_1_1665) ec81416_4995_1_281 (ec81416_4995_1_2339 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_445) (Nat.mul (nat_lit 10) ec81416_4995_1_600) (ec81416_4995_1_2673 i (nat_lit 20971513) (ec81416_4995_1_3104 i)) (ec81416_4995_1_2662 i (ec81416_4995_1_2311 i) ec81416_4995_1_600 (nat_lit 10) (ec81416_4995_1_2652 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2667 i ec81416_4995_1_1053 ec81416_4995_1_1665 Bool.true Bool.true (ec81416_4995_1_2665 i ec81416_4995_1_970 Bool.true (nat_lit 9) (ec81416_4995_1_2666 i ec81416_4995_1_256 (ec81416_4995_1_2295 i) ec81416_4995_1_586 ec81416_4995_1_711 (ec81416_4995_1_2662 i ec81416_4995_1_153 ec81416_4995_1_449 (nat_lit 2097152) (ec81416_4995_1_2652 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i))) (ec81416_4995_1_2646 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4995_1_256 (ec81416_4995_1_2299 i) (ec81416_4995_1_2295 i) (ec81416_4995_1_3091 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2295 i) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) (ec81416_4995_1_2789 D c i genericMarker)))))) (ec81416_4995_1_2667 i ec81416_4995_1_968 ec81416_4995_1_1332 Bool.true Bool.false (ec81416_4995_1_2666 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_594 ec81416_4995_1_708 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2656 i) ec81416_4995_1_288 ec81416_4995_1_594 (ec81416_4995_1_2673 i (nat_lit 7) (ec81416_4995_1_3104 i))) (ec81416_4995_1_2664 i ec81416_4995_1_90 ec81416_4995_1_662 (nat_lit 10) (ec81416_4995_1_2646 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) ec81416_4995_1_2215) (ec81416_4995_1_2665 i ec81416_4995_1_1291 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2295 i) ec81416_4995_1_90) (ec81416_4995_1_2311 i) ec81416_4995_1_1035 ec81416_4995_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2656 i) (ec81416_4995_1_2295 i) ec81416_4995_1_90 ec81416_4995_1_701 ec81416_4995_1_660 (ec81416_4995_1_2652 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (ec81416_4995_1_2652 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) (ec81416_4995_1_2646 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2344 i) ((by decide +kernel))).1 (ec81416_4995_1_2971 D c i genericMarker)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2621 i) ec81416_4995_1_854 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2621 i) (ec81416_4995_1_2311 i) (ec81416_4995_1_2314 i) ec81416_4995_1_420 ec81416_4995_1_606 (ec81416_4995_1_2631 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i)) (ec81416_4995_1_2618 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2281 i) (ec81416_4995_1_2279 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2821 i) (ec81416_4995_1_2393 i))))))))) (ec81416_4995_1_2709 i ec81416_4995_1_1137 ec81416_4995_1_1299 Bool.true Bool.false (ec81416_4995_1_2708 i ec81416_4995_1_1058 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_632 ec81416_4995_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2693 i) ec81416_4995_1_288 ec81416_4995_1_632 (ec81416_4995_1_2716 i (nat_lit 7) (ec81416_4995_1_3142 i))) (ec81416_4995_1_2707 i ec81416_4995_1_90 ec81416_4995_1_678 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) ec81416_4995_1_2215)) (ec81416_4995_1_2708 i ec81416_4995_1_1252 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2314 i) ec81416_4995_1_90) (ec81416_4995_1_2335 i) ec81416_4995_1_1025 ec81416_4995_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2693 i) (ec81416_4995_1_2314 i) ec81416_4995_1_90 ec81416_4995_1_650 ec81416_4995_1_681 (ec81416_4995_1_2700 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i)) (ec81416_4995_1_2700 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) (ec81416_4995_1_2704 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2302 i) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2372 i) ((by decide +kernel))).1 (ec81416_4995_1_3199 D c i genericMarker))))))

private theorem ec81416_4995_1_3401 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) ec81416_4995_1_26 ec81416_4995_1_502 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3113 D c i k ec81416_4995_1_26 (ec81416_4995_1_2281 i) ec81416_4995_1_502 (ec81416_4995_1_3397 D c i k)

private theorem ec81416_4995_1_3402 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1249 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3115 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650599933081496660954054948)) (ec81416_4995_1_3401 D c i k)

private theorem ec81416_4995_1_3404 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_153) (Nat.mul (nat_lit 1048576) ec81416_4995_1_1270) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3134 D c i k ec81416_4995_1_153 ec81416_4995_1_1270 (nat_lit 1048576) (ec81416_4995_1_3402 D c i k)

private theorem ec81416_4995_1_3406 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) ec81416_4995_1_2060 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add ec81416_4995_1_2003 ec81416_4995_1_2060) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3002 D c i k ec81416_4995_1_2003 ec81416_4995_1_2060 Bool.true Bool.true (ec81416_4995_1_3002 D c i k ec81416_4995_1_1584 ec81416_4995_1_1763 Bool.false Bool.true (ec81416_4995_1_2997 D c i k ec81416_4995_1_1545 Bool.false (nat_lit 49) (ec81416_4995_1_2995 D c i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1092 ec81416_4995_1_1033 (ec81416_4995_1_2986 D c i k ec81416_4995_1_212 (ec81416_4995_1_2297 i) (ec81416_4995_1_2345 i) (ec81416_4995_1_3289 D c i k)) (ec81416_4995_1_2987 D c i k ec81416_4995_1_131 (ec81416_4995_1_2281 i) ec81416_4995_1_1111 (ec81416_4995_1_3295 D c i k)) (ec81416_4995_1_2821 i))) (ec81416_4995_1_2997 D c i k ec81416_4995_1_1746 Bool.true (nat_lit 99) (ec81416_4995_1_2996 D c i k (ec81416_4995_1_2307 i) (ec81416_4995_1_2351 c i k) ec81416_4995_1_1338 ec81416_4995_1_1212 (ec81416_4995_1_2986 D c i k ec81416_4995_1_825 (ec81416_4995_1_2307 i) (ec81416_4995_1_2950 D c i k) (ec81416_4995_1_3162 D c i k)) (ec81416_4995_1_2987 D c i k ec81416_4995_1_658 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2743 i) (ec81416_4995_1_3255 D c i k)) (ec81416_4995_1_3286 D c hc i genericMarker k a))))

private theorem ec81416_4995_1_3409 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2313 c i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1846 ec81416_4995_1_1177) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3029 D c i k (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_1846 ec81416_4995_1_1177 (ec81416_4995_1_3034 D c i k (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_1411 ec81416_4995_1_1438 (ec81416_4995_1_3023 D c i k ec81416_4995_1_729 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2865 D c i k) (ec81416_4995_1_3301 D c i k)) (ec81416_4995_1_3023 D c i k ec81416_4995_1_775 (ec81416_4995_1_2253 i) (ec81416_4995_1_2878 D c i k) (ec81416_4995_1_3292 D c i k))) (ec81416_4995_1_3024 D c i k ec81416_4995_1_54 (ec81416_4995_1_2316 c i k) ec81416_4995_1_522 (ec81416_4995_1_3348 D c i k))

private theorem ec81416_4995_1_3410 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1846 ec81416_4995_1_1177) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3409 D c i k (ec81416_4995_1_2318 c i k)

private theorem ec81416_4995_1_3414 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2349 i) (ec81416_4995_1_2319 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1693 ec81416_4995_1_1892) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2349 i) (ec81416_4995_1_2319 i) ec81416_4995_1_1693 ec81416_4995_1_1892 (ec81416_4995_1_3098 D c i k (ec81416_4995_1_2307 i) ec81416_4995_1_1679 (nat_lit 65536) (ec81416_4995_1_3222 D c i k)) (ec81416_4995_1_3099 D c i k (ec81416_4995_1_2278 i) ec81416_4995_1_292 ec81416_4995_1_1657 ec81416_4995_1_1278 (ec81416_4995_1_3094 D c i k ec81416_4995_1_1104 (ec81416_4995_1_2278 i) (ec81416_4995_1_3045 D c i k) (ec81416_4995_1_3221 D c i k)) (ec81416_4995_1_3398 D c i k))

private theorem ec81416_4995_1_3415 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1693 ec81416_4995_1_1892) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3414 D c i k (ec81416_4995_1_2563 i)

private theorem ec81416_4995_1_3416 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2451 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1503 ec81416_4995_1_1529) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3126 D c i k (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2451 D i k) ec81416_4995_1_1503 ec81416_4995_1_1529 (ec81416_4995_1_3120 D c i k ec81416_4995_1_750 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2869 D c i k) (ec81416_4995_1_3364 D c i k)) (ec81416_4995_1_3115 D c i k ec81416_4995_1_767 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2909 D c i k) (ec81416_4995_1_3354 D c i k))

private theorem ec81416_4995_1_3418 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1460 ec81416_4995_1_1447) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2272 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1460 ec81416_4995_1_1447 (ec81416_4995_1_3095 D c i k ec81416_4995_1_676 (ec81416_4995_1_2272 i) (ec81416_4995_1_2818 D c i k) (ec81416_4995_1_3356 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_636 (ec81416_4995_1_2265 i) (ec81416_4995_1_2797 D c i k) (ec81416_4995_1_3366 D c i k))

private theorem ec81416_4995_1_3419 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_1976) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3035 D c i k ec81416_4995_1_1976 Bool.false (nat_lit 15) (ec81416_4995_1_3410 D c i k)

private theorem ec81416_4995_1_3422 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1460 ec81416_4995_1_1447) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3418 D c i k (ec81416_4995_1_2789 D c i genericMarker)

private theorem ec81416_4995_1_3423 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1603 ec81416_4995_1_1510) Bool.false :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3131 D c i k (ec81416_4995_1_2277 i) (ec81416_4995_1_2351 c i k) ec81416_4995_1_1603 ec81416_4995_1_1510 (ec81416_4995_1_3120 D c i k ec81416_4995_1_892 (ec81416_4995_1_2277 i) (ec81416_4995_1_2973 D c i k) (ec81416_4995_1_3326 D c i k)) (ec81416_4995_1_3115 D c i k ec81416_4995_1_750 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2869 D c i k) (ec81416_4995_1_3364 D c i k)) (ec81416_4995_1_3243 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3425 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2059) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_2059 Bool.true (nat_lit 15) (ec81416_4995_1_3415 D c i k)

private theorem ec81416_4995_1_3427 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2084 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1867 ec81416_4995_1_2084) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1867 ec81416_4995_1_2084 Bool.false Bool.true (ec81416_4995_1_3422 D c i genericMarker k)

private theorem ec81416_4995_1_3428 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add ec81416_4995_1_1804 ec81416_4995_1_1980) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3002 D c i k ec81416_4995_1_1804 ec81416_4995_1_1980 Bool.false Bool.false (ec81416_4995_1_2997 D c i k ec81416_4995_1_1790 Bool.false (nat_lit 99) (ec81416_4995_1_2995 D c i k (ec81416_4995_1_2302 i) (ec81416_4995_1_2307 i) ec81416_4995_1_1363 ec81416_4995_1_1345 (ec81416_4995_1_2986 D c i k ec81416_4995_1_840 (ec81416_4995_1_2302 i) (ec81416_4995_1_2968 D c i k) (ec81416_4995_1_2983 D c i k)) (ec81416_4995_1_2987 D c i k ec81416_4995_1_825 (ec81416_4995_1_2307 i) (ec81416_4995_1_2950 D c i k) (ec81416_4995_1_3162 D c i k)) (ec81416_4995_1_2410 i))) (ec81416_4995_1_3002 D c i k ec81416_4995_1_1616 ec81416_4995_1_1683 Bool.false Bool.false (ec81416_4995_1_2997 D c i k ec81416_4995_1_1586 Bool.false (nat_lit 49) (ec81416_4995_1_2995 D c i k (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1109 ec81416_4995_1_1084 (ec81416_4995_1_2986 D c i k ec81416_4995_1_310 (ec81416_4995_1_2279 i) (ec81416_4995_1_2516 i) (ec81416_4995_1_3284 D c i k)) (ec81416_4995_1_2987 D c i k ec81416_4995_1_212 (ec81416_4995_1_2297 i) (ec81416_4995_1_2345 i) (ec81416_4995_1_3289 D c i k)) (ec81416_4995_1_2393 i))) (ec81416_4995_1_2997 D c i k ec81416_4995_1_1655 Bool.false (nat_lit 24) (ec81416_4995_1_2995 D c i k (ec81416_4995_1_2272 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1187 ec81416_4995_1_1140 (ec81416_4995_1_2986 D c i k ec81416_4995_1_576 (ec81416_4995_1_2272 i) (ec81416_4995_1_2715 i) (ec81416_4995_1_3267 D c i k)) (ec81416_4995_1_2987 D c i k ec81416_4995_1_438 (ec81416_4995_1_2265 i) (ec81416_4995_1_2663 i) (ec81416_4995_1_3272 D c i k)) (ec81416_4995_1_2789 D c i genericMarker))))

private theorem ec81416_4995_1_3429 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2302 i) ec81416_4995_1_261 → False :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2302 i) ec81416_4995_1_261) (ec81416_4995_1_2335 i) ec81416_4995_1_1008 (ec81416_4995_1_159 (ec81416_4995_1_2302 i) ec81416_4995_1_153 (ec81416_4995_1_3249 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 419443320) ec81416_4995_1_371 (ec81416_4995_1_2608 i) (Nat.add ec81416_4995_1_1444 ec81416_4995_1_1352) ec81416_4995_1_1008 (ec81416_4995_1_2335 i) (Nat.add ec81416_4995_1_644 ec81416_4995_1_721) (ec81416_4995_1_408 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_2645 i) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_644 ec81416_4995_1_721 (ec81416_4995_1_2643 i ec81416_4995_1_137 ec81416_4995_1_273 (ec81416_4995_1_2474 i) (ec81416_4995_1_2860 i)) (ec81416_4995_1_2659 i ec81416_4995_1_763 ec81416_4995_1_707 (nat_lit 64) (ec81416_4995_1_2643 i ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i) (ec81416_4995_1_2640 i)))) (ec81416_4995_1_2641 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419443320)) (ec81416_4995_1_3065 i)) (nat_lit 49) ((by decide +kernel)) (ec81416_4995_1_2660 i ec81416_4995_1_1444 ec81416_4995_1_1352 Bool.true Bool.true (ec81416_4995_1_2660 i ec81416_4995_1_753 ec81416_4995_1_1133 Bool.false Bool.true (ec81416_4995_1_2654 i ec81416_4995_1_693 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_2645 i) ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_623 (nat_lit 0) (ec81416_4995_1_2641 i ec81416_4995_1_137 ec81416_4995_1_273 (ec81416_4995_1_2474 i) (ec81416_4995_1_2860 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2645 i)) ec81416_4995_1_529)) (ec81416_4995_1_2654 i ec81416_4995_1_1069 Bool.true (nat_lit 319) (ec81416_4995_1_2649 i ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_723 ec81416_4995_1_647 (ec81416_4995_1_2648 i ec81416_4995_1_763 ec81416_4995_1_680 (nat_lit 10) (ec81416_4995_1_2641 i ec81416_4995_1_186 ec81416_4995_1_763 (ec81416_4995_1_2546 i) (ec81416_4995_1_2640 i))) (ec81416_4995_1_2659 i ec81416_4995_1_153 ec81416_4995_1_532 (nat_lit 7) (ec81416_4995_1_3066 i)) ec81416_4995_1_2203))) (ec81416_4995_1_2660 i ec81416_4995_1_1009 ec81416_4995_1_718 Bool.true Bool.true (ec81416_4995_1_2654 i ec81416_4995_1_950 Bool.true (nat_lit 9) (ec81416_4995_1_2649 i ec81416_4995_1_255 (ec81416_4995_1_2366 i) ec81416_4995_1_669 ec81416_4995_1_556 (ec81416_4995_1_2648 i ec81416_4995_1_153 ec81416_4995_1_592 (nat_lit 10485753) (ec81416_4995_1_2641 i ec81416_4995_1_24 ec81416_4995_1_153 (ec81416_4995_1_2402 i) (ec81416_4995_1_2979 i))) (ec81416_4995_1_2659 i (ec81416_4995_1_2335 i) ec81416_4995_1_495 (nat_lit 5) (ec81416_4995_1_2643 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419443320)) (ec81416_4995_1_3065 i))) (ec81416_4995_1_3399 D c i genericMarker))) (ec81416_4995_1_2654 i ec81416_4995_1_634 Bool.true (nat_lit 104855289) (ec81416_4995_1_2649 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2645 i)) (ec81416_4995_1_3066 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

private theorem ec81416_4995_1_3430 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_261 (ec81416_4995_1_2302 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_2302 i) ec81416_4995_1_261 (ec81416_4995_1_3429 D c i genericMarker)

private theorem ec81416_4995_1_3431 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ (nat_lit 17178820607)) ec81416_4995_1_1933) Bool.false :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3123 D c i k ec81416_4995_1_1933 Bool.false (nat_lit 17178820607) (ec81416_4995_1_3423 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3433 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add ec81416_4995_1_1775 ec81416_4995_1_2011) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3002 D c i k ec81416_4995_1_1775 ec81416_4995_1_2011 Bool.false Bool.false (ec81416_4995_1_2997 D c i k ec81416_4995_1_1761 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2985 D c i k) (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2380 D i k) ec81416_4995_1_1264 ec81416_4995_1_1322 (ec81416_4995_1_2986 D c i k ec81416_4995_1_743 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2855 D c i k) (ec81416_4995_1_3214 D c i k)) (ec81416_4995_1_3215 D c i k) (ec81416_4995_1_2377 D i k))) (ec81416_4995_1_3002 D c i k ec81416_4995_1_1734 ec81416_4995_1_1667 Bool.false Bool.false (ec81416_4995_1_2997 D c i k ec81416_4995_1_1720 Bool.false (nat_lit 49) (ec81416_4995_1_2995 D c i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_1019 ec81416_4995_1_1397 (ec81416_4995_1_2986 D c i k ec81416_4995_1_131 (ec81416_4995_1_2281 i) ec81416_4995_1_1111 (ec81416_4995_1_3295 D c i k)) (ec81416_4995_1_3003 D c i k (ec81416_4995_1_2302 i) ec81416_4995_1_1367 (nat_lit 2) (ec81416_4995_1_2987 D c i k ec81416_4995_1_840 (ec81416_4995_1_2302 i) (ec81416_4995_1_2968 D c i k) (ec81416_4995_1_2983 D c i k))) (ec81416_4995_1_2651 i))) (ec81416_4995_1_2997 D c i k ec81416_4995_1_1643 Bool.false (nat_lit 24) (ec81416_4995_1_2995 D c i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_1154 ec81416_4995_1_1144 (ec81416_4995_1_2986 D c i k ec81416_4995_1_438 (ec81416_4995_1_2265 i) (ec81416_4995_1_2663 i) (ec81416_4995_1_3272 D c i k)) (ec81416_4995_1_3003 D c i k (ec81416_4995_1_2279 i) ec81416_4995_1_1118 (nat_lit 2) (ec81416_4995_1_2987 D c i k ec81416_4995_1_310 (ec81416_4995_1_2279 i) (ec81416_4995_1_2516 i) (ec81416_4995_1_3284 D c i k))) (ec81416_4995_1_2629 i))))

private theorem ec81416_4995_1_3434 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) ec81416_4995_1_2143 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add ec81416_4995_1_2104 ec81416_4995_1_2143) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3002 D c i k ec81416_4995_1_2104 ec81416_4995_1_2143 Bool.false Bool.true (ec81416_4995_1_3428 D c i genericMarker k)

private theorem ec81416_4995_1_3435 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (Nat.add (Nat.add ec81416_4995_1_2210 ec81416_4995_1_2213) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec81416_4995_1_1606) ec81416_4995_1_1371)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) (Nat.add ec81416_4995_1_2210 ec81416_4995_1_2213) s → @LE.le Real Real.instLE (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2374 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k) (Nat.add ec81416_4995_1_2210 ec81416_4995_1_2213) (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2374 D i k) ec81416_4995_1_1371 (Nat.mul (nat_lit 2) ec81416_4995_1_1606) (ec81416_4995_1_3394 D c i k) (ec81416_4995_1_3139 D c i k (ec81416_4995_1_2329 D i k) ec81416_4995_1_1606 (nat_lit 2) (ec81416_4995_1_3120 D c i k ec81416_4995_1_938 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_3007 D c i k) (ec81416_4995_1_3318 D c i k)))

private theorem ec81416_4995_1_3436 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (Nat.add (Nat.add ec81416_4995_1_2210 ec81416_4995_1_2213) (Nat.mul (Nat.succ (nat_lit 262143)) (Nat.add (Nat.mul (nat_lit 2) ec81416_4995_1_1606) ec81416_4995_1_1371)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) (Nat.add ec81416_4995_1_2210 ec81416_4995_1_2213) s → @LE.le Real Real.instLE (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2374 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3435 D c i k (nat_lit 262143)

private theorem ec81416_4995_1_3437 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) (Nat.add ec81416_4995_1_2210 ec81416_4995_1_2213) s → @LE.le Real Real.instLE (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2374 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3436 D c i k ((by decide +kernel))

private theorem ec81416_4995_1_3438 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496660954054948) ec81416_4995_1_1249 (ec81416_4995_1_3109 D c i k)) (Nat.add ec81416_4995_1_2210 ec81416_4995_1_2213) Bool.true → @LE.le Real Real.instLE (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2374 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3437 D c i k Bool.true

private theorem ec81416_4995_1_3444 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2349 i) (ec81416_4995_1_2319 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1723 ec81416_4995_1_1910) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3126 D c i k (ec81416_4995_1_2349 i) (ec81416_4995_1_2319 i) ec81416_4995_1_1723 ec81416_4995_1_1910 (ec81416_4995_1_3139 D c i k (ec81416_4995_1_2307 i) ec81416_4995_1_1708 (nat_lit 65536) (ec81416_4995_1_3228 D c i k)) (ec81416_4995_1_3137 D c i k (ec81416_4995_1_2278 i) ec81416_4995_1_292 ec81416_4995_1_1691 ec81416_4995_1_1312 (ec81416_4995_1_3115 D c i k ec81416_4995_1_1148 (ec81416_4995_1_2278 i) (ec81416_4995_1_3067 D c i k) (ec81416_4995_1_3229 D c i k)) (ec81416_4995_1_3404 D c i k))

private theorem ec81416_4995_1_3445 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1439 ec81416_4995_1_1449) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_1439 ec81416_4995_1_1449 (ec81416_4995_1_3095 D c i k ec81416_4995_1_636 (ec81416_4995_1_2265 i) (ec81416_4995_1_2797 D c i k) (ec81416_4995_1_3366 D c i k)) (ec81416_4995_1_3101 D c i k (ec81416_4995_1_2279 i) ec81416_4995_1_1416 (nat_lit 2) (ec81416_4995_1_3094 D c i k ec81416_4995_1_591 (ec81416_4995_1_2279 i) (ec81416_4995_1_2761 D c i k) (ec81416_4995_1_3370 D c i k)))

private theorem ec81416_4995_1_3446 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1373 ec81416_4995_1_1463) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) ec81416_4995_1_1373 ec81416_4995_1_1463 (ec81416_4995_1_3095 D c i k ec81416_4995_1_389 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2714 D c i k) (ec81416_4995_1_3377 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_676 (ec81416_4995_1_2272 i) (ec81416_4995_1_2818 D c i k) (ec81416_4995_1_3356 D c i k))

private theorem ec81416_4995_1_3447 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1723 ec81416_4995_1_1910) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3444 D c i k (ec81416_4995_1_2563 i)

private theorem ec81416_4995_1_3449 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1966 ec81416_4995_1_1975) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1966 ec81416_4995_1_1975 Bool.false Bool.false (ec81416_4995_1_3097 D c i k ec81416_4995_1_1958 Bool.false (nat_lit 15) (ec81416_4995_1_3102 D c i k (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) ec81416_4995_1_1651 ec81416_4995_1_1556 (ec81416_4995_1_3095 D c i k ec81416_4995_1_1104 (ec81416_4995_1_2278 i) (ec81416_4995_1_3045 D c i k) (ec81416_4995_1_3221 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_864 (ec81416_4995_1_2253 i) (ec81416_4995_1_2966 D c i k) (ec81416_4995_1_3322 D c i k)) (ec81416_4995_1_2263 i))) (ec81416_4995_1_3097 D c i k ec81416_4995_1_1967 Bool.false (nat_lit 524287) (ec81416_4995_1_3106 D c i k (ec81416_4995_1_2252 k) (ec81416_4995_1_2258 k) ec81416_4995_1_1600 ec81416_4995_1_1654 (ec81416_4995_1_3095 D c i k ec81416_4995_1_945 (ec81416_4995_1_2252 k) (ec81416_4995_1_3010 D c i k) (ec81416_4995_1_3303 D c i k)) (ec81416_4995_1_3101 D c i k (ec81416_4995_1_2235 k) ec81416_4995_1_1636 (nat_lit 2) (ec81416_4995_1_3094 D c i k ec81416_4995_1_1075 (ec81416_4995_1_2235 k) (ec81416_4995_1_3041 D c i k) (ec81416_4995_1_3258 D c i k))) (ec81416_4995_1_2304 k)))

private theorem ec81416_4995_1_3450 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1439 ec81416_4995_1_1449) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3445 D c i k (ec81416_4995_1_2629 i)

private theorem ec81416_4995_1_3452 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1373 ec81416_4995_1_1463) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3446 D c i k (ec81416_4995_1_2727 D c i genericMarker)

private theorem ec81416_4995_1_3458 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1987 ec81416_4995_1_1993) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_1987 ec81416_4995_1_1993 Bool.false Bool.false (ec81416_4995_1_3123 D c i k ec81416_4995_1_1982 Bool.false (nat_lit 17178820607) (ec81416_4995_1_3132 D c i k (ec81416_4995_1_2307 i) (ec81416_4995_1_2277 i) ec81416_4995_1_1708 ec81416_4995_1_1596 (ec81416_4995_1_3228 D c i k) (ec81416_4995_1_3115 D c i k ec81416_4995_1_892 (ec81416_4995_1_2277 i) (ec81416_4995_1_2973 D c i k) (ec81416_4995_1_3326 D c i k)) (ec81416_4995_1_2477 i))) (ec81416_4995_1_3123 D c i k ec81416_4995_1_1986 Bool.false (nat_lit 524287) (ec81416_4995_1_3135 D c i k (ec81416_4995_1_2252 k) (ec81416_4995_1_2258 k) ec81416_4995_1_1624 ec81416_4995_1_1689 (ec81416_4995_1_3120 D c i k ec81416_4995_1_1001 (ec81416_4995_1_2252 k) (ec81416_4995_1_3017 D c i k) (ec81416_4995_1_3306 D c i k)) (ec81416_4995_1_3134 D c i k (ec81416_4995_1_2235 k) ec81416_4995_1_1670 (nat_lit 2) (ec81416_4995_1_3115 D c i k ec81416_4995_1_1130 (ec81416_4995_1_2235 k) (ec81416_4995_1_3052 D c i k) (ec81416_4995_1_3261 D c i k))) (ec81416_4995_1_2304 k)))

private theorem ec81416_4995_1_3460 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2223 c k) ec81416_4995_1_292) (Nat.add ec81416_4995_1_1514 ec81416_4995_1_1278) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3099 D c i k (ec81416_4995_1_2223 c k) ec81416_4995_1_292 ec81416_4995_1_1514 ec81416_4995_1_1278 (ec81416_4995_1_3094 D c i k ec81416_4995_1_794 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2957 D c i k) (ec81416_4995_1_3330 D c i k)) (ec81416_4995_1_3398 D c i k)

private theorem ec81416_4995_1_3461 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2069) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3123 D c i k ec81416_4995_1_2069 Bool.true (nat_lit 15) (ec81416_4995_1_3447 D c i k)

private theorem ec81416_4995_1_3463 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2126 ec81416_4995_1_2145) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2126 ec81416_4995_1_2145 Bool.false Bool.false (ec81416_4995_1_3449 D c i k)

private theorem ec81416_4995_1_3464 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_1906 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1851 ec81416_4995_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1851 ec81416_4995_1_1906 Bool.false Bool.false (ec81416_4995_1_3450 D c i k)

private theorem ec81416_4995_1_3465 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2144 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1836 ec81416_4995_1_2144) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1836 ec81416_4995_1_2144 Bool.true Bool.false (ec81416_4995_1_3452 D c i genericMarker k)

private theorem ec81416_4995_1_3467 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1424 ec81416_4995_1_1401) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1424 ec81416_4995_1_1401 (ec81416_4995_1_3095 D c i k ec81416_4995_1_591 (ec81416_4995_1_2279 i) (ec81416_4995_1_2761 D c i k) (ec81416_4995_1_3370 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_491 (ec81416_4995_1_2297 i) (ec81416_4995_1_2738 D c i k) (ec81416_4995_1_3374 D c i k))

private theorem ec81416_4995_1_3468 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_1710 ec81416_4995_1_2063) (Bool.or Bool.true Bool.false) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2900 i k ec81416_4995_1_1710 ec81416_4995_1_2063 Bool.true Bool.false (ec81416_4995_1_2900 i k ec81416_4995_1_1431 ec81416_4995_1_959 Bool.true Bool.true (ec81416_4995_1_2902 i k ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_926 ec81416_4995_1_885 (ec81416_4995_1_2901 i k ec81416_4995_1_763 ec81416_4995_1_879 (nat_lit 100) (ec81416_4995_1_2896 i k ec81416_4995_1_139 ec81416_4995_1_763 (ec81416_4995_1_2433 i k) (ec81416_4995_1_3238 i k))) (ec81416_4995_1_2898 i k ec81416_4995_1_153 ec81416_4995_1_830 (nat_lit 70) (ec81416_4995_1_3257 i k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec81416_4995_1_2903 i k ec81416_4995_1_893 Bool.true (nat_lit 87068632027909083627449) (ec81416_4995_1_2902 i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_830 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2889 i k)) (ec81416_4995_1_3257 i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_4995_1_2900 i k ec81416_4995_1_1454 ec81416_4995_1_1972 Bool.false Bool.false (ec81416_4995_1_2903 i k ec81416_4995_1_1422 Bool.false (nat_lit 4) (ec81416_4995_1_2899 i k (ec81416_4995_1_2321 i k) (ec81416_4995_1_2320 i k) ec81416_4995_1_964 ec81416_4995_1_851 (ec81416_4995_1_2896 i k ec81416_4995_1_298 (ec81416_4995_1_2321 i k) (ec81416_4995_1_2642 i k) (ec81416_4995_1_3212 i k)) (ec81416_4995_1_2898 i k (ec81416_4995_1_2276 i k) ec81416_4995_1_793 (nat_lit 20) (ec81416_4995_1_2895 i k (nat_lit 1) (ec81416_4995_1_2276 i k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348274528111636334567940)) (ec81416_4995_1_3256 i k))) (ec81416_4995_1_2376 i k))) (ec81416_4995_1_2900 i k ec81416_4995_1_1619 ec81416_4995_1_1648 Bool.false Bool.false (ec81416_4995_1_2903 i k ec81416_4995_1_1587 Bool.false (nat_lit 2359) (ec81416_4995_1_2899 i k (ec81416_4995_1_2324 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1213 ec81416_4995_1_931 (ec81416_4995_1_2901 i k (ec81416_4995_1_2302 i) ec81416_4995_1_1193 (nat_lit 2) (ec81416_4995_1_2896 i k ec81416_4995_1_731 (ec81416_4995_1_2302 i) (ec81416_4995_1_2828 i k) (ec81416_4995_1_2893 i k))) (ec81416_4995_1_2895 i k ec81416_4995_1_235 (ec81416_4995_1_2281 i) (ec81416_4995_1_2495 i k) (ec81416_4995_1_3224 i k)) (ec81416_4995_1_2651 i))) (ec81416_4995_1_2903 i k ec81416_4995_1_1629 Bool.false (nat_lit 1179) (ec81416_4995_1_2899 i k (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1123 ec81416_4995_1_1155 (ec81416_4995_1_2901 i k (ec81416_4995_1_2279 i) ec81416_4995_1_1061 (nat_lit 2) (ec81416_4995_1_2896 i k ec81416_4995_1_546 (ec81416_4995_1_2279 i) (ec81416_4995_1_2750 i k) (ec81416_4995_1_3178 i k))) (ec81416_4995_1_2895 i k ec81416_4995_1_688 (ec81416_4995_1_2265 i) (ec81416_4995_1_2805 i k) (ec81416_4995_1_3151 i k)) (ec81416_4995_1_2629 i)))))

private theorem ec81416_4995_1_3469 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1424 ec81416_4995_1_1401) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3467 D c i k (ec81416_4995_1_2393 i)

private theorem ec81416_4995_1_3472 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1479 ec81416_4995_1_1469) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3132 D c i k (ec81416_4995_1_2272 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1479 ec81416_4995_1_1469 (ec81416_4995_1_3120 D c i k ec81416_4995_1_687 (ec81416_4995_1_2272 i) (ec81416_4995_1_2815 D c i k) (ec81416_4995_1_3369 D c i k)) (ec81416_4995_1_3115 D c i k ec81416_4995_1_641 (ec81416_4995_1_2265 i) (ec81416_4995_1_2796 D c i k) (ec81416_4995_1_3376 D c i k))

private theorem ec81416_4995_1_3473 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_2135 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_2123 ec81416_4995_1_2135) (Bool.or Bool.true Bool.true) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2900 i k ec81416_4995_1_2123 ec81416_4995_1_2135 Bool.true Bool.true (ec81416_4995_1_3468 i k)

private theorem ec81416_4995_1_3474 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1479 ec81416_4995_1_1469) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3472 D c i k (ec81416_4995_1_2789 D c i genericMarker)

private theorem ec81416_4995_1_3477 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_1829) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_1829 Bool.false (nat_lit 1) (ec81416_4995_1_3469 D c i k)

private theorem ec81416_4995_1_3480 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_2089 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1884 ec81416_4995_1_2089) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_1884 ec81416_4995_1_2089 Bool.false Bool.true (ec81416_4995_1_3474 D c i genericMarker k)

private theorem ec81416_4995_1_3481 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add ec81416_4995_1_1532 ec81416_4995_1_1913) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2998 D c i k ec81416_4995_1_1532 ec81416_4995_1_1913 Bool.true Bool.true (ec81416_4995_1_3005 D c i k ec81416_4995_1_1505 Bool.true (nat_lit 1) (ec81416_4995_1_3004 D c i k ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_1017 ec81416_4995_1_993 (ec81416_4995_1_3000 D c i k ec81416_4995_1_763 ec81416_4995_1_1002 (nat_lit 100) (ec81416_4995_1_2991 D c i k ec81416_4995_1_17 ec81416_4995_1_763 ec81416_4995_1_499 (ec81416_4995_1_3298 D c i k))) (ec81416_4995_1_2999 D c i k ec81416_4995_1_153 ec81416_4995_1_948 (nat_lit 70) (ec81416_4995_1_3309 D c i k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec81416_4995_1_2998 D c i k ec81416_4995_1_1056 ec81416_4995_1_1772 Bool.true Bool.false (ec81416_4995_1_3005 D c i k ec81416_4995_1_975 Bool.true (nat_lit 1844674407370955161459) (ec81416_4995_1_3004 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_948 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2988 D c i k)) (ec81416_4995_1_3309 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec81416_4995_1_3005 D c i k ec81416_4995_1_1758 Bool.false (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_2988 D c i k) (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2380 D i k) ec81416_4995_1_1284 ec81416_4995_1_1319 (ec81416_4995_1_2991 D c i k ec81416_4995_1_748 (ec81416_4995_1_2375 D i k) (ec81416_4995_1_2854 D c i k) (ec81416_4995_1_3213 D c i k)) (ec81416_4995_1_2990 D c i k ec81416_4995_1_761 (ec81416_4995_1_2380 D i k) (ec81416_4995_1_2908 D c i k) (ec81416_4995_1_3191 D c i k)) (ec81416_4995_1_2377 D i k))))

private theorem ec81416_4995_1_3486 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) ec81416_4995_1_2113 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add ec81416_4995_1_2048 ec81416_4995_1_2113) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2998 D c i k ec81416_4995_1_2048 ec81416_4995_1_2113 Bool.true Bool.false (ec81416_4995_1_3481 D c i k)

private theorem ec81416_4995_1_3488 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1466 ec81416_4995_1_1464) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3132 D c i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_1466 ec81416_4995_1_1464 (ec81416_4995_1_3120 D c i k ec81416_4995_1_641 (ec81416_4995_1_2265 i) (ec81416_4995_1_2796 D c i k) (ec81416_4995_1_3376 D c i k)) (ec81416_4995_1_3134 D c i k (ec81416_4995_1_2279 i) ec81416_4995_1_1448 (nat_lit 2) (ec81416_4995_1_3115 D c i k ec81416_4995_1_581 (ec81416_4995_1_2279 i) (ec81416_4995_1_2758 D c i k) (ec81416_4995_1_3379 D c i k)))

private theorem ec81416_4995_1_3491 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1404 ec81416_4995_1_1476) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3126 D c i k (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) ec81416_4995_1_1404 ec81416_4995_1_1476 (ec81416_4995_1_3120 D c i k ec81416_4995_1_297 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2712 D c i k) (ec81416_4995_1_3386 D c i k)) (ec81416_4995_1_3115 D c i k ec81416_4995_1_687 (ec81416_4995_1_2272 i) (ec81416_4995_1_2815 D c i k) (ec81416_4995_1_3369 D c i k))

private theorem ec81416_4995_1_3493 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1466 ec81416_4995_1_1464) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3488 D c i k (ec81416_4995_1_2629 i)

private theorem ec81416_4995_1_3494 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1404 ec81416_4995_1_1476) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3491 D c i k (ec81416_4995_1_2727 D c i genericMarker)

private theorem ec81416_4995_1_3496 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1389 ec81416_4995_1_1327) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1389 ec81416_4995_1_1327 (ec81416_4995_1_3095 D c i k ec81416_4995_1_491 (ec81416_4995_1_2297 i) (ec81416_4995_1_2738 D c i k) (ec81416_4995_1_3374 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_114 (ec81416_4995_1_2281 i) (ec81416_4995_1_2392 c i k) (ec81416_4995_1_3383 D c i k))

private theorem ec81416_4995_1_3499 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1389 ec81416_4995_1_1327) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3496 D c i k (ec81416_4995_1_2821 i)

private theorem ec81416_4995_1_3500 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1783 ec81416_4995_1_1219) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_1783 ec81416_4995_1_1219 Bool.true Bool.true (ec81416_4995_1_3030 D c i k (ec81416_4995_1_2230 D c) (ec81416_4995_1_2272 i) ec81416_4995_1_1295 ec81416_4995_1_1405 (ec81416_4995_1_3023 D c i k ec81416_4995_1_385 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2718 D c i k) (ec81416_4995_1_3333 D c i k)) (ec81416_4995_1_3316 D c i k) (ec81416_4995_1_2727 D c i genericMarker)) (ec81416_4995_1_3035 D c i k ec81416_4995_1_1173 Bool.true (nat_lit 77368817485118537503604735) (ec81416_4995_1_3030 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_1158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_3027 D c i k)) (ec81416_4995_1_3357 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_4995_1_3501 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2223 c k) ec81416_4995_1_292) (Nat.add ec81416_4995_1_1557 ec81416_4995_1_1312) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3137 D c i k (ec81416_4995_1_2223 c k) ec81416_4995_1_292 ec81416_4995_1_1557 ec81416_4995_1_1312 (ec81416_4995_1_3115 D c i k ec81416_4995_1_803 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2956 D c i k) (ec81416_4995_1_3345 D c i k)) (ec81416_4995_1_3404 D c i k)

private theorem ec81416_4995_1_3503 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_1928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1874 ec81416_4995_1_1928) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_1874 ec81416_4995_1_1928 Bool.false Bool.false (ec81416_4995_1_3493 D c i k)

private theorem ec81416_4995_1_3505 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_895 ec81416_4995_1_1176) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2902 i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_895 ec81416_4995_1_1176 (ec81416_4995_1_2901 i k ec81416_4995_1_153 ec81416_4995_1_836 (nat_lit 18446744073709551616) (ec81416_4995_1_2896 i k ec81416_4995_1_73 ec81416_4995_1_153 (ec81416_4995_1_2365 i k) (ec81416_4995_1_3248 i k))) (ec81416_4995_1_2895 i k ec81416_4995_1_731 (ec81416_4995_1_2302 i) (ec81416_4995_1_2828 i k) (ec81416_4995_1_2893 i k)) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3507 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_1358 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1855 ec81416_4995_1_1358) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_1855 ec81416_4995_1_1358 Bool.true Bool.true (ec81416_4995_1_3494 D c i genericMarker k)

private theorem ec81416_4995_1_3509 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1443 ec81416_4995_1_1426) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3132 D c i k (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1443 ec81416_4995_1_1426 (ec81416_4995_1_3120 D c i k ec81416_4995_1_581 (ec81416_4995_1_2279 i) (ec81416_4995_1_2758 D c i k) (ec81416_4995_1_3379 D c i k)) (ec81416_4995_1_3115 D c i k ec81416_4995_1_507 (ec81416_4995_1_2297 i) (ec81416_4995_1_2735 D c i k) (ec81416_4995_1_3382 D c i k))

private theorem ec81416_4995_1_3511 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1443 ec81416_4995_1_1426) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3509 D c i k (ec81416_4995_1_2393 i)

private theorem ec81416_4995_1_3513 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.mul (Nat.succ (nat_lit 4719)) ec81416_4995_1_1551) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2903 i k ec81416_4995_1_1551 Bool.true (nat_lit 4719) (ec81416_4995_1_3505 D c i genericMarker k)

private theorem ec81416_4995_1_3514 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) ec81416_4995_1_2096 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1954 ec81416_4995_1_2096) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_1954 ec81416_4995_1_2096 Bool.true Bool.true (ec81416_4995_1_3500 D c i genericMarker k)

private theorem ec81416_4995_1_3515 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_1794) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_1794 Bool.false (nat_lit 1) (ec81416_4995_1_3499 D c i k)

private theorem ec81416_4995_1_3517 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_1605 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_1585 ec81416_4995_1_1605) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2900 i k ec81416_4995_1_1585 ec81416_4995_1_1605 Bool.true Bool.true (ec81416_4995_1_3513 D c i genericMarker k)

private theorem ec81416_4995_1_3518 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_2009 ec81416_4995_1_1909) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_2009 ec81416_4995_1_1909 Bool.false Bool.false (ec81416_4995_1_3035 D c i k ec81416_4995_1_2002 Bool.false (nat_lit 15) (ec81416_4995_1_3032 D c i k (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2426 D i k) ec81416_4995_1_1238 ec81416_4995_1_1880 (ec81416_4995_1_3023 D c i k ec81416_4995_1_196 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2545 c i k) (ec81416_4995_1_3340 D c i k)) (ec81416_4995_1_3036 D c i k (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2252 k) ec81416_4995_1_1462 ec81416_4995_1_1480 (ec81416_4995_1_3024 D c i k ec81416_4995_1_822 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2913 D c i k) (ec81416_4995_1_3283 D c i k)) (ec81416_4995_1_3024 D c i k ec81416_4995_1_837 (ec81416_4995_1_2252 k) (ec81416_4995_1_2949 D c i k) (ec81416_4995_1_3270 D c i k))) (ec81416_4995_1_2401 D i k))) (ec81416_4995_1_3035 D c i k ec81416_4995_1_1899 Bool.false (nat_lit 15) (ec81416_4995_1_3029 D c i k (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) ec81416_4995_1_1574 ec81416_4995_1_1446 (ec81416_4995_1_3023 D c i k ec81416_4995_1_1043 (ec81416_4995_1_2278 i) (ec81416_4995_1_2982 D c i k) (ec81416_4995_1_3167 D c i k)) (ec81416_4995_1_3024 D c i k ec81416_4995_1_775 (ec81416_4995_1_2253 i) (ec81416_4995_1_2878 D c i k) (ec81416_4995_1_3292 D c i k)) (ec81416_4995_1_2263 i)))

private theorem ec81416_4995_1_3523 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1870 ec81416_4995_1_1818) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_1870 ec81416_4995_1_1818 Bool.false Bool.false (ec81416_4995_1_3035 D c i k ec81416_4995_1_1853 Bool.false (nat_lit 2097085) (ec81416_4995_1_3032 D c i k (ec81416_4995_1_2324 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1610 ec81416_4995_1_1211 (ec81416_4995_1_3039 D c i k (ec81416_4995_1_2302 i) ec81416_4995_1_1598 (nat_lit 2) (ec81416_4995_1_3023 D c i k ec81416_4995_1_1074 (ec81416_4995_1_2302 i) (ec81416_4995_1_3012 D c i k) (ec81416_4995_1_3022 D c i k))) (ec81416_4995_1_3024 D c i k ec81416_4995_1_119 (ec81416_4995_1_2281 i) (ec81416_4995_1_2381 c i k) (ec81416_4995_1_3343 D c i k)) (ec81416_4995_1_2651 i))) (ec81416_4995_1_3035 D c i k ec81416_4995_1_1801 Bool.false (nat_lit 1048542) (ec81416_4995_1_3032 D c i k (ec81416_4995_1_2309 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1372 ec81416_4995_1_1377 (ec81416_4995_1_3039 D c i k (ec81416_4995_1_2279 i) ec81416_4995_1_1341 (nat_lit 2) (ec81416_4995_1_3023 D c i k ec81416_4995_1_612 (ec81416_4995_1_2279 i) (ec81416_4995_1_2760 D c i k) (ec81416_4995_1_3321 D c i k))) (ec81416_4995_1_3024 D c i k ec81416_4995_1_665 (ec81416_4995_1_2265 i) (ec81416_4995_1_2793 D c i k) (ec81416_4995_1_3315 D c i k)) (ec81416_4995_1_2629 i)))

private theorem ec81416_4995_1_3524 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_1841) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3123 D c i k ec81416_4995_1_1841 Bool.false (nat_lit 1) (ec81416_4995_1_3511 D c i k)

private theorem ec81416_4995_1_3526 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2426 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1334 ec81416_4995_1_1951) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3106 D c i k (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2426 D i k) ec81416_4995_1_1334 ec81416_4995_1_1951 (ec81416_4995_1_3095 D c i k ec81416_4995_1_183 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2542 c i k) (ec81416_4995_1_3380 D c i k)) (ec81416_4995_1_3099 D c i k (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2252 k) ec81416_4995_1_1576 ec81416_4995_1_1594 (ec81416_4995_1_3094 D c i k ec81416_4995_1_899 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2976 D c i k) (ec81416_4995_1_3313 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_945 (ec81416_4995_1_2252 k) (ec81416_4995_1_3010 D c i k) (ec81416_4995_1_3303 D c i k)))

private theorem ec81416_4995_1_3527 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_1903 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1811 ec81416_4995_1_1903) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1811 ec81416_4995_1_1903 Bool.false Bool.true (ec81416_4995_1_3515 D c i k)

private theorem ec81416_4995_1_3528 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1334 ec81416_4995_1_1951) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3526 D c i k (ec81416_4995_1_2401 D i k)

private theorem ec81416_4995_1_3529 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) ec81416_4995_1_2137 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_2124 ec81416_4995_1_2137) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_2124 ec81416_4995_1_2137 Bool.false Bool.false (ec81416_4995_1_3518 D c i k)

private theorem ec81416_4995_1_3533 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 524287)) ec81416_4995_1_2041) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_2041 Bool.false (nat_lit 524287) (ec81416_4995_1_3528 D c i k)

private theorem ec81416_4995_1_3535 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2399 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1276 ec81416_4995_1_1348) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2399 D i k) ec81416_4995_1_1276 ec81416_4995_1_1348 (ec81416_4995_1_3095 D c i k ec81416_4995_1_55 (ec81416_4995_1_2316 c i k) ec81416_4995_1_497 (ec81416_4995_1_3387 D c i k)) (ec81416_4995_1_3384 D c i k)

private theorem ec81416_4995_1_3541 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2399 D i k) ec81416_4995_1_292) (Nat.add ec81416_4995_1_1348 ec81416_4995_1_1278) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3099 D c i k (ec81416_4995_1_2399 D i k) ec81416_4995_1_292 ec81416_4995_1_1348 ec81416_4995_1_1278 (ec81416_4995_1_3384 D c i k) (ec81416_4995_1_3398 D c i k)

private theorem ec81416_4995_1_3542 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1847 ec81416_4995_1_1789) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_1847 ec81416_4995_1_1789 Bool.false Bool.false (ec81416_4995_1_3033 D c i k (ec81416_4995_1_166 c) (ec81416_4995_1_2230 D c) ec81416_4995_1_1550 ec81416_4995_1_1279 (ec81416_4995_1_3039 D c i k (ec81416_4995_1_94 c) ec81416_4995_1_1521 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_3027 D c i k) (ec81416_4995_1_50 c) ec81416_4995_1_1521 (ec81416_4995_1_3024 D c i k ec81416_4995_1_952 (ec81416_4995_1_50 c) (ec81416_4995_1_2970 D c i k) (ec81416_4995_1_3231 D c i k)))) (ec81416_4995_1_3024 D c i k ec81416_4995_1_385 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2718 D c i k) (ec81416_4995_1_3333 D c i k)) (ec81416_4995_1_2221 D c)) (ec81416_4995_1_3035 D c i k ec81416_4995_1_1779 Bool.false (nat_lit 2097085) (ec81416_4995_1_3032 D c i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) ec81416_4995_1_1311 ec81416_4995_1_1337 (ec81416_4995_1_3023 D c i k ec81416_4995_1_490 (ec81416_4995_1_2297 i) (ec81416_4995_1_2737 D c i k) (ec81416_4995_1_3329 D c i k)) (ec81416_4995_1_3024 D c i k ec81416_4995_1_612 (ec81416_4995_1_2279 i) (ec81416_4995_1_2760 D c i k) (ec81416_4995_1_3321 D c i k)) (ec81416_4995_1_2393 i)))

private theorem ec81416_4995_1_3546 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) ec81416_4995_1_2140 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_2068 ec81416_4995_1_2140) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_2068 ec81416_4995_1_2140 Bool.false Bool.true (ec81416_4995_1_3542 D c i k)

private theorem ec81416_4995_1_3548 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2426 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1365 ec81416_4995_1_1963) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3135 D c i k (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2426 D i k) ec81416_4995_1_1365 ec81416_4995_1_1963 (ec81416_4995_1_3120 D c i k ec81416_4995_1_220 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2532 c i k) (ec81416_4995_1_3388 D c i k)) (ec81416_4995_1_3137 D c i k (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2252 k) ec81416_4995_1_1613 ec81416_4995_1_1633 (ec81416_4995_1_3115 D c i k ec81416_4995_1_938 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_3007 D c i k) (ec81416_4995_1_3318 D c i k)) (ec81416_4995_1_3115 D c i k ec81416_4995_1_1001 (ec81416_4995_1_2252 k) (ec81416_4995_1_3017 D c i k) (ec81416_4995_1_3306 D c i k)))

private theorem ec81416_4995_1_3551 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1365 ec81416_4995_1_1963) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3548 D c i k (ec81416_4995_1_2401 D i k)

private theorem ec81416_4995_1_3552 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1430 ec81416_4995_1_1320) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3132 D c i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1430 ec81416_4995_1_1320 (ec81416_4995_1_3120 D c i k ec81416_4995_1_507 (ec81416_4995_1_2297 i) (ec81416_4995_1_2735 D c i k) (ec81416_4995_1_3382 D c i k)) (ec81416_4995_1_3115 D c i k ec81416_4995_1_26 (ec81416_4995_1_2281 i) ec81416_4995_1_502 (ec81416_4995_1_3397 D c i k))

private theorem ec81416_4995_1_3555 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2004 ec81416_4995_1_1839) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2004 ec81416_4995_1_1839 Bool.false Bool.false (ec81416_4995_1_3097 D c i k ec81416_4995_1_1999 Bool.false (nat_lit 17179869183) (ec81416_4995_1_3102 D c i k (ec81416_4995_1_2302 i) (ec81416_4995_1_2307 i) ec81416_4995_1_1686 ec81416_4995_1_1672 (ec81416_4995_1_3095 D c i k ec81416_4995_1_1178 (ec81416_4995_1_2302 i) (ec81416_4995_1_3087 D c i k) (ec81416_4995_1_3093 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_1152 (ec81416_4995_1_2307 i) (ec81416_4995_1_3070 D c i k) (ec81416_4995_1_3181 D c i k)) (ec81416_4995_1_2410 i))) (ec81416_4995_1_3477 D c i k)

private theorem ec81416_4995_1_3556 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1430 ec81416_4995_1_1320) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3552 D c i k (ec81416_4995_1_2821 i)

private theorem ec81416_4995_1_3560 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ (nat_lit 524287)) ec81416_4995_1_2053) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3123 D c i k ec81416_4995_1_2053 Bool.false (nat_lit 524287) (ec81416_4995_1_3551 D c i k)

private theorem ec81416_4995_1_3561 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add ec81416_4995_1_986 ec81416_4995_1_1382) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3004 D c i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_986 ec81416_4995_1_1382 (ec81416_4995_1_3000 D c i k ec81416_4995_1_153 ec81416_4995_1_935 (nat_lit 18446744073709551616) (ec81416_4995_1_2991 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820652800)) (ec81416_4995_1_3304 D c i k))) (ec81416_4995_1_3163 D c i k) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3562 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2180 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2117 ec81416_4995_1_2180) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2117 ec81416_4995_1_2180 Bool.false Bool.true (ec81416_4995_1_3555 D c i k)

private theorem ec81416_4995_1_3563 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ (nat_lit 1)) ec81416_4995_1_1802) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3123 D c i k ec81416_4995_1_1802 Bool.false (nat_lit 1) (ec81416_4995_1_3556 D c i k)

private theorem ec81416_4995_1_3566 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2399 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1353 ec81416_4995_1_1371) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3126 D c i k (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2399 D i k) ec81416_4995_1_1353 ec81416_4995_1_1371 (ec81416_4995_1_3120 D c i k ec81416_4995_1_132 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2342 i) (ec81416_4995_1_3392 D c i k)) (ec81416_4995_1_3394 D c i k)

private theorem ec81416_4995_1_3568 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.mul (Nat.succ (nat_lit 99)) ec81416_4995_1_1687) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3005 D c i k ec81416_4995_1_1687 Bool.true (nat_lit 99) (ec81416_4995_1_3561 D c i genericMarker k)

private theorem ec81416_4995_1_3570 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2275 c k) (ec81416_4995_1_2249 c k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1628 ec81416_4995_1_1834) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2275 c k) (ec81416_4995_1_2249 c k) ec81416_4995_1_1628 ec81416_4995_1_1834 (ec81416_4995_1_3098 D c i k (ec81416_4995_1_2255 c k) ec81416_4995_1_1614 (nat_lit 65536) (ec81416_4995_1_3095 D c i k ec81416_4995_1_984 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3015 D c i k) (ec81416_4995_1_3290 D c i k))) (ec81416_4995_1_3460 D c i k)

private theorem ec81416_4995_1_3572 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1628 ec81416_4995_1_1834) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3570 D c i k (ec81416_4995_1_2520 c hc k a)

private theorem ec81416_4995_1_3573 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add ec81416_4995_1_1618 ec81416_4995_1_1970) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2998 D c i k ec81416_4995_1_1618 ec81416_4995_1_1970 Bool.false Bool.false (ec81416_4995_1_3005 D c i k ec81416_4995_1_1590 Bool.false (nat_lit 49) (ec81416_4995_1_2994 D c i k (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1116 ec81416_4995_1_1081 (ec81416_4995_1_2991 D c i k ec81416_4995_1_349 (ec81416_4995_1_2279 i) (ec81416_4995_1_2515 i) (ec81416_4995_1_3285 D c i k)) (ec81416_4995_1_2990 D c i k ec81416_4995_1_179 (ec81416_4995_1_2297 i) (ec81416_4995_1_2352 i) (ec81416_4995_1_3288 D c i k)) (ec81416_4995_1_2393 i))) (ec81416_4995_1_2998 D c i k ec81416_4995_1_1681 ec81416_4995_1_1580 Bool.false Bool.false (ec81416_4995_1_3005 D c i k ec81416_4995_1_1653 Bool.false (nat_lit 24) (ec81416_4995_1_2994 D c i k (ec81416_4995_1_2272 i) (ec81416_4995_1_2265 i) ec81416_4995_1_1175 ec81416_4995_1_1143 (ec81416_4995_1_2991 D c i k ec81416_4995_1_535 (ec81416_4995_1_2272 i) (ec81416_4995_1_2717 i) (ec81416_4995_1_3268 D c i k)) (ec81416_4995_1_2990 D c i k ec81416_4995_1_424 (ec81416_4995_1_2265 i) (ec81416_4995_1_2669 i) (ec81416_4995_1_3271 D c i k)) (ec81416_4995_1_2789 D c i genericMarker))) (ec81416_4995_1_3005 D c i k ec81416_4995_1_1540 Bool.false (nat_lit 49) (ec81416_4995_1_2994 D c i k (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) ec81416_4995_1_1064 ec81416_4995_1_1016 (ec81416_4995_1_2991 D c i k ec81416_4995_1_179 (ec81416_4995_1_2297 i) (ec81416_4995_1_2352 i) (ec81416_4995_1_3288 D c i k)) (ec81416_4995_1_2990 D c i k ec81416_4995_1_98 (ec81416_4995_1_2281 i) ec81416_4995_1_1102 (ec81416_4995_1_3296 D c i k)) (ec81416_4995_1_2821 i))))

private theorem ec81416_4995_1_3576 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_1919 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1817 ec81416_4995_1_1919) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_1817 ec81416_4995_1_1919 Bool.false Bool.true (ec81416_4995_1_3563 D c i k)

private theorem ec81416_4995_1_3577 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) ec81416_4995_1_2154 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add ec81416_4995_1_2077 ec81416_4995_1_2154) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2998 D c i k ec81416_4995_1_2077 ec81416_4995_1_2154 Bool.false Bool.true (ec81416_4995_1_3573 D c i genericMarker k)

private theorem ec81416_4995_1_3578 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2035) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_2035 Bool.true (nat_lit 15) (ec81416_4995_1_3572 D c hc i k a)

private theorem ec81416_4995_1_3582 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2313 c i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1923 ec81416_4995_1_1288) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3102 D c i k (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_1923 ec81416_4995_1_1288 (ec81416_4995_1_3105 D c i k (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_1515 ec81416_4995_1_1547 (ec81416_4995_1_3095 D c i k ec81416_4995_1_794 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2957 D c i k) (ec81416_4995_1_3330 D c i k)) (ec81416_4995_1_3095 D c i k ec81416_4995_1_864 (ec81416_4995_1_2253 i) (ec81416_4995_1_2966 D c i k) (ec81416_4995_1_3322 D c i k))) (ec81416_4995_1_3094 D c i k ec81416_4995_1_55 (ec81416_4995_1_2316 c i k) ec81416_4995_1_497 (ec81416_4995_1_3387 D c i k))

private theorem ec81416_4995_1_3583 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1923 ec81416_4995_1_1288) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3582 D c i k (ec81416_4995_1_2318 c i k)

private theorem ec81416_4995_1_3584 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2062 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2039 ec81416_4995_1_2062) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2039 ec81416_4995_1_2062 Bool.true Bool.true (ec81416_4995_1_3578 D c hc i k a)

private theorem ec81416_4995_1_3585 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3119 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2399 D i k) ec81416_4995_1_292) (Nat.add ec81416_4995_1_1371 ec81416_4995_1_1312) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3137 D c i k (ec81416_4995_1_2399 D i k) ec81416_4995_1_292 ec81416_4995_1_1371 ec81416_4995_1_1312 (ec81416_4995_1_3394 D c i k) (ec81416_4995_1_3404 D c i k)

private theorem ec81416_4995_1_3587 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_2052 ec81416_4995_1_2001) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_2052 ec81416_4995_1_2001 Bool.false Bool.true (ec81416_4995_1_3035 D c i k ec81416_4995_1_2046 Bool.false (nat_lit 1048575) (ec81416_4995_1_3029 D c i k (ec81416_4995_1_2266 c k) (ec81416_4995_1_2255 c k) ec81416_4995_1_1922 ec81416_4995_1_1507 (ec81416_4995_1_3034 D c i k (ec81416_4995_1_50 c) (ec81416_4995_1_2235 k) ec81416_4995_1_1516 ec81416_4995_1_1552 (ec81416_4995_1_3023 D c i k ec81416_4995_1_952 (ec81416_4995_1_50 c) (ec81416_4995_1_2970 D c i k) (ec81416_4995_1_3231 D c i k)) (ec81416_4995_1_3023 D c i k ec81416_4995_1_992 (ec81416_4995_1_2235 k) (ec81416_4995_1_2977 D c i k) (ec81416_4995_1_3203 D c i k))) (ec81416_4995_1_3024 D c i k ec81416_4995_1_901 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2961 D c i k) (ec81416_4995_1_3253 D c i k)) (ec81416_4995_1_2510 c hc k a))) (ec81416_4995_1_3035 D c i k ec81416_4995_1_1995 Bool.true (nat_lit 15) (ec81416_4995_1_3030 D c i k (ec81416_4995_1_2275 c k) (ec81416_4995_1_2249 c k) ec81416_4995_1_1522 ec81416_4995_1_1770 (ec81416_4995_1_3039 D c i k (ec81416_4995_1_2255 c k) ec81416_4995_1_1508 (nat_lit 65536) (ec81416_4995_1_3023 D c i k ec81416_4995_1_901 (ec81416_4995_1_2255 c k) (ec81416_4995_1_2961 D c i k) (ec81416_4995_1_3253 D c i k))) (ec81416_4995_1_3036 D c i k (ec81416_4995_1_2223 c k) ec81416_4995_1_292 ec81416_4995_1_1417 ec81416_4995_1_1172 (ec81416_4995_1_3024 D c i k ec81416_4995_1_729 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2865 D c i k) (ec81416_4995_1_3301 D c i k)) (ec81416_4995_1_3028 D c i k ec81416_4995_1_153 ec81416_4995_1_1158 (nat_lit 1048576) (ec81416_4995_1_3357 D c i k))) (ec81416_4995_1_2520 c hc k a)))

private theorem ec81416_4995_1_3588 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2023) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_2023 Bool.false (nat_lit 15) (ec81416_4995_1_3583 D c i k)

private theorem ec81416_4995_1_3592 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2042 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2025 ec81416_4995_1_2042) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2025 ec81416_4995_1_2042 Bool.false Bool.false (ec81416_4995_1_3588 D c i k)

private theorem ec81416_4995_1_3594 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2020 ec81416_4995_1_1860) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_2020 ec81416_4995_1_1860 Bool.false Bool.false (ec81416_4995_1_3123 D c i k ec81416_4995_1_2015 Bool.false (nat_lit 17179869183) (ec81416_4995_1_3132 D c i k (ec81416_4995_1_2302 i) (ec81416_4995_1_2307 i) ec81416_4995_1_1716 ec81416_4995_1_1697 (ec81416_4995_1_3120 D c i k ec81416_4995_1_1197 (ec81416_4995_1_2302 i) (ec81416_4995_1_3089 D c i k) (ec81416_4995_1_3121 D c i k)) (ec81416_4995_1_3115 D c i k ec81416_4995_1_1191 (ec81416_4995_1_2307 i) (ec81416_4995_1_3086 D c i k) (ec81416_4995_1_3185 D c i k)) (ec81416_4995_1_2410 i))) (ec81416_4995_1_3524 D c i k)

private theorem ec81416_4995_1_3596 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1824 ec81416_4995_1_1748) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_1824 ec81416_4995_1_1748 Bool.false Bool.false (ec81416_4995_1_3035 D c i k ec81416_4995_1_1815 Bool.false (nat_lit 1048542) (ec81416_4995_1_3032 D c i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) ec81416_4995_1_1383 ec81416_4995_1_1405 (ec81416_4995_1_3023 D c i k ec81416_4995_1_665 (ec81416_4995_1_2265 i) (ec81416_4995_1_2793 D c i k) (ec81416_4995_1_3315 D c i k)) (ec81416_4995_1_3316 D c i k) (ec81416_4995_1_2789 D c i genericMarker))) (ec81416_4995_1_3035 D c i k ec81416_4995_1_1741 Bool.false (nat_lit 2097085) (ec81416_4995_1_3032 D c i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) ec81416_4995_1_1200 ec81416_4995_1_1325 (ec81416_4995_1_3023 D c i k ec81416_4995_1_119 (ec81416_4995_1_2281 i) (ec81416_4995_1_2381 c i k) (ec81416_4995_1_3343 D c i k)) (ec81416_4995_1_3024 D c i k ec81416_4995_1_490 (ec81416_4995_1_2297 i) (ec81416_4995_1_2737 D c i k) (ec81416_4995_1_3329 D c i k)) (ec81416_4995_1_2821 i)))

private theorem ec81416_4995_1_3599 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) ec81416_4995_1_2141 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_2055 ec81416_4995_1_2141) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_2055 ec81416_4995_1_2141 Bool.false Bool.true (ec81416_4995_1_3596 D c i genericMarker k)

private theorem ec81416_4995_1_3600 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_2185 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2121 ec81416_4995_1_2185) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_2121 ec81416_4995_1_2185 Bool.false Bool.true (ec81416_4995_1_3594 D c i k)

private theorem ec81416_4995_1_3603 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2275 c k) (ec81416_4995_1_2249 c k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1660 ec81416_4995_1_1852) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3126 D c i k (ec81416_4995_1_2275 c k) (ec81416_4995_1_2249 c k) ec81416_4995_1_1660 ec81416_4995_1_1852 (ec81416_4995_1_3139 D c i k (ec81416_4995_1_2255 c k) ec81416_4995_1_1645 (nat_lit 65536) (ec81416_4995_1_3120 D c i k ec81416_4995_1_1040 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3037 D c i k) (ec81416_4995_1_3294 D c i k))) (ec81416_4995_1_3501 D c i k)

private theorem ec81416_4995_1_3607 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1660 ec81416_4995_1_1852) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3603 D c i k (ec81416_4995_1_2520 c hc k a)

private theorem ec81416_4995_1_3608 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2044) Bool.true :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3123 D c i k ec81416_4995_1_2044 Bool.true (nat_lit 15) (ec81416_4995_1_3607 D c hc i k a)

private theorem ec81416_4995_1_3612 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_2073 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2049 ec81416_4995_1_2073) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_2049 ec81416_4995_1_2073 Bool.true Bool.true (ec81416_4995_1_3608 D c hc i k a)

private theorem ec81416_4995_1_3613 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1192 ec81416_4995_1_1599) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3030 D c i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_1192 ec81416_4995_1_1599 (ec81416_4995_1_3039 D c i k ec81416_4995_1_153 ec81416_4995_1_1150 (nat_lit 18446744073709551616) (ec81416_4995_1_3023 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 309475269940474150144441240)) (ec81416_4995_1_3351 D c i k))) (ec81416_4995_1_3024 D c i k ec81416_4995_1_1074 (ec81416_4995_1_2302 i) (ec81416_4995_1_3012 D c i k) (ec81416_4995_1_3022 D c i k)) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3615 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @Eq Real (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2313 c i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1938 ec81416_4995_1_1356) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3132 D c i k (ec81416_4995_1_2313 c i k) (ec81416_4995_1_2316 c i k) ec81416_4995_1_1938 ec81416_4995_1_1356 (ec81416_4995_1_3125 D c i k (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i) ec81416_4995_1_1548 ec81416_4995_1_1569 (ec81416_4995_1_3120 D c i k ec81416_4995_1_803 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2956 D c i k) (ec81416_4995_1_3345 D c i k)) (ec81416_4995_1_3120 D c i k ec81416_4995_1_860 (ec81416_4995_1_2253 i) (ec81416_4995_1_2965 D c i k) (ec81416_4995_1_3336 D c i k))) (ec81416_4995_1_3115 D c i k ec81416_4995_1_132 (ec81416_4995_1_2316 c i k) (ec81416_4995_1_2342 i) (ec81416_4995_1_3392 D c i k))

private theorem ec81416_4995_1_3617 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1938 ec81416_4995_1_1356) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3615 D c i k (ec81416_4995_1_2318 c i k)

private theorem ec81416_4995_1_3619 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.mul (Nat.succ (nat_lit 4194171)) ec81416_4995_1_1832) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3035 D c i k ec81416_4995_1_1832 Bool.true (nat_lit 4194171) (ec81416_4995_1_3613 D c i genericMarker k)

private theorem ec81416_4995_1_3623 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ (nat_lit 15)) ec81416_4995_1_2029) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3123 D c i k ec81416_4995_1_2029 Bool.false (nat_lit 15) (ec81416_4995_1_3617 D c i k)

private theorem ec81416_4995_1_3625 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) ec81416_4995_1_2102 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1848 ec81416_4995_1_2102) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_1848 ec81416_4995_1_2102 Bool.true Bool.false (ec81416_4995_1_3619 D c i genericMarker k)

private theorem ec81416_4995_1_3627 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_1926 ec81416_4995_1_2075) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_1926 ec81416_4995_1_2075 Bool.false Bool.false (ec81416_4995_1_3035 D c i k ec81416_4995_1_1911 Bool.false (nat_lit 15) (ec81416_4995_1_3032 D c i k (ec81416_4995_1_2252 k) (ec81416_4995_1_2258 k) ec81416_4995_1_1485 ec81416_4995_1_1579 (ec81416_4995_1_3023 D c i k ec81416_4995_1_837 (ec81416_4995_1_2252 k) (ec81416_4995_1_2949 D c i k) (ec81416_4995_1_3270 D c i k)) (ec81416_4995_1_3028 D c i k (ec81416_4995_1_2235 k) ec81416_4995_1_1555 (nat_lit 2) (ec81416_4995_1_3230 D c i k)) (ec81416_4995_1_2304 k))) (ec81416_4995_1_3523 D c i k)

private theorem ec81416_4995_1_3629 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_2057 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2038 ec81416_4995_1_2057) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_2038 ec81416_4995_1_2057 Bool.false Bool.false (ec81416_4995_1_3623 D c i k)

private theorem ec81416_4995_1_3642 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1977 ec81416_4995_1_2130) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_1977 ec81416_4995_1_2130 Bool.false Bool.false (ec81416_4995_1_3123 D c i k ec81416_4995_1_1971 Bool.false (nat_lit 15) (ec81416_4995_1_3132 D c i k (ec81416_4995_1_2278 i) (ec81416_4995_1_2253 i) ec81416_4995_1_1685 ec81416_4995_1_1577 (ec81416_4995_1_3120 D c i k ec81416_4995_1_1148 (ec81416_4995_1_2278 i) (ec81416_4995_1_3067 D c i k) (ec81416_4995_1_3229 D c i k)) (ec81416_4995_1_3115 D c i k ec81416_4995_1_860 (ec81416_4995_1_2253 i) (ec81416_4995_1_2965 D c i k) (ec81416_4995_1_3336 D c i k)) (ec81416_4995_1_2263 i))) (ec81416_4995_1_3458 D c i k)

private theorem ec81416_4995_1_3646 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_2152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2168 ec81416_4995_1_2152) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_2168 ec81416_4995_1_2152 Bool.false Bool.false (ec81416_4995_1_3642 D c i k)

private theorem ec81416_4995_1_3654 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2472 D i k) (ec81416_4995_1_2449 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1527 ec81416_4995_1_1767) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k (ec81416_4995_1_2472 D i k) (ec81416_4995_1_2449 D i k) ec81416_4995_1_1527 ec81416_4995_1_1767 (ec81416_4995_1_3098 D c i k (ec81416_4995_1_2451 D i k) ec81416_4995_1_1499 (nat_lit 65536) (ec81416_4995_1_3095 D c i k ec81416_4995_1_784 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2911 D c i k) (ec81416_4995_1_3341 D c i k))) (ec81416_4995_1_3541 D c i k)

private theorem ec81416_4995_1_3656 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1285 ec81416_4995_1_1690) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3103 D c i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_1285 ec81416_4995_1_1690 (ec81416_4995_1_3098 D c i k ec81416_4995_1_153 ec81416_4995_1_1234 (nat_lit 18446744073709551616) (ec81416_4995_1_3095 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650599933081496592238772516)) (ec81416_4995_1_3390 D c i k))) (ec81416_4995_1_3180 D c i k) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3662 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ (nat_lit 17179869179)) ec81416_4995_1_1905) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3097 D c i k ec81416_4995_1_1905 Bool.true (nat_lit 17179869179) (ec81416_4995_1_3656 D c i genericMarker k)

private theorem ec81416_4995_1_3663 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_1957 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1918 ec81416_4995_1_1957) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1918 ec81416_4995_1_1957 Bool.true Bool.true (ec81416_4995_1_3662 D c i genericMarker k)

private theorem ec81416_4995_1_3665 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1321 ec81416_4995_1_1713) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3126 D c i k ec81416_4995_1_261 (ec81416_4995_1_2302 i) ec81416_4995_1_1321 ec81416_4995_1_1713 (ec81416_4995_1_3139 D c i k ec81416_4995_1_153 ec81416_4995_1_1268 (nat_lit 18446744073709551616) (ec81416_4995_1_3120 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650599933081496660954054948)) (ec81416_4995_1_3401 D c i k))) (ec81416_4995_1_3183 D c i k) (ec81416_4995_1_3430 D c i genericMarker)

private theorem ec81416_4995_1_3666 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ (nat_lit 17179869179)) ec81416_4995_1_1936) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3123 D c i k ec81416_4995_1_1936 Bool.true (nat_lit 17179869179) (ec81416_4995_1_3665 D c i genericMarker k)

private theorem ec81416_4995_1_3671 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_1947 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1943 ec81416_4995_1_1947) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_1943 ec81416_4995_1_1947 Bool.true Bool.false (ec81416_4995_1_3666 D c i genericMarker k)

private theorem ec81416_4995_1_3672 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1851 ec81416_4995_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3464 D c i k (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_3092 D c i k) (ec81416_4995_1_166 c) (ec81416_4995_1_2230 D c) ec81416_4995_1_1646 ec81416_4995_1_1375 (ec81416_4995_1_3098 D c i k (ec81416_4995_1_94 c) ec81416_4995_1_1630 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_3092 D c i k) (ec81416_4995_1_50 c) ec81416_4995_1_1630 (ec81416_4995_1_3094 D c i k ec81416_4995_1_1042 (ec81416_4995_1_50 c) (ec81416_4995_1_3021 D c i k) (ec81416_4995_1_3274 D c i k)))) (ec81416_4995_1_3094 D c i k ec81416_4995_1_389 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2714 D c i k) (ec81416_4995_1_3377 D c i k)) (ec81416_4995_1_2221 D c))

private theorem ec81416_4995_1_3673 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2472 D i k) (ec81416_4995_1_2449 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1559 ec81416_4995_1_1786) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3126 D c i k (ec81416_4995_1_2472 D i k) (ec81416_4995_1_2449 D i k) ec81416_4995_1_1559 ec81416_4995_1_1786 (ec81416_4995_1_3139 D c i k (ec81416_4995_1_2451 D i k) ec81416_4995_1_1513 (nat_lit 65536) (ec81416_4995_1_3120 D c i k ec81416_4995_1_767 (ec81416_4995_1_2451 D i k) (ec81416_4995_1_2909 D c i k) (ec81416_4995_1_3354 D c i k))) (ec81416_4995_1_3585 D c i k)

private theorem ec81416_4995_1_3676 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1855 ec81416_4995_1_1358) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3507 D c i genericMarker k (ec81416_4995_1_3123 D c i k ec81416_4995_1_1324 Bool.true (nat_lit 316912649983270373804442910719) (ec81416_4995_1_3126 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_1270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_3119 D c i k)) (ec81416_4995_1_3402 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_4995_1_3678 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_2170 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2005 ec81416_4995_1_2170) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_2005 ec81416_4995_1_2170 Bool.true Bool.true (ec81416_4995_1_3676 D c i genericMarker k)

private theorem ec81416_4995_1_3679 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add ec81416_4995_1_2048 ec81416_4995_1_2113) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3486 D c i k (ec81416_4995_1_2998 D c i k ec81416_4995_1_1733 ec81416_4995_1_2028 Bool.false Bool.false (ec81416_4995_1_3005 D c i k ec81416_4995_1_1725 Bool.false (nat_lit 49) (ec81416_4995_1_2994 D c i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_1024 ec81416_4995_1_1392 (ec81416_4995_1_2991 D c i k ec81416_4995_1_98 (ec81416_4995_1_2281 i) ec81416_4995_1_1102 (ec81416_4995_1_3296 D c i k)) (ec81416_4995_1_2999 D c i k (ec81416_4995_1_2302 i) ec81416_4995_1_1382 (nat_lit 2) (ec81416_4995_1_3163 D c i k)) (ec81416_4995_1_2651 i))) (ec81416_4995_1_2998 D c i k ec81416_4995_1_1666 ec81416_4995_1_1806 Bool.false Bool.false (ec81416_4995_1_3005 D c i k ec81416_4995_1_1635 Bool.false (nat_lit 24) (ec81416_4995_1_2994 D c i k (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_1142 ec81416_4995_1_1161 (ec81416_4995_1_2991 D c i k ec81416_4995_1_424 (ec81416_4995_1_2265 i) (ec81416_4995_1_2669 i) (ec81416_4995_1_3271 D c i k)) (ec81416_4995_1_2999 D c i k (ec81416_4995_1_2279 i) ec81416_4995_1_1103 (nat_lit 2) (ec81416_4995_1_2990 D c i k ec81416_4995_1_349 (ec81416_4995_1_2279 i) (ec81416_4995_1_2515 i) (ec81416_4995_1_3285 D c i k))) (ec81416_4995_1_2629 i))) (ec81416_4995_1_3005 D c i k ec81416_4995_1_1793 Bool.false (nat_lit 199) (ec81416_4995_1_2994 D c i k (ec81416_4995_1_2302 i) (ec81416_4995_1_2307 i) ec81416_4995_1_1379 ec81416_4995_1_1339 (ec81416_4995_1_2991 D c i k ec81416_4995_1_844 (ec81416_4995_1_2302 i) (ec81416_4995_1_2969 D c i k) (ec81416_4995_1_2984 D c i k)) (ec81416_4995_1_2990 D c i k ec81416_4995_1_809 (ec81416_4995_1_2307 i) (ec81416_4995_1_2951 D c i k) (ec81416_4995_1_3164 D c i k)) (ec81416_4995_1_2410 i)))))

private theorem ec81416_4995_1_3680 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) ec81416_4995_1_2179 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add ec81416_4995_1_2166 ec81416_4995_1_2179) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2998 D c i k ec81416_4995_1_2166 ec81416_4995_1_2179 Bool.true Bool.true (ec81416_4995_1_3679 D c i k)

private theorem ec81416_4995_1_3682 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1874 ec81416_4995_1_1928) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3503 D c i k (ec81416_4995_1_3131 D c i k (ec81416_4995_1_166 c) (ec81416_4995_1_2230 D c) ec81416_4995_1_1677 ec81416_4995_1_1390 (ec81416_4995_1_3139 D c i k (ec81416_4995_1_94 c) ec81416_4995_1_1650 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_3119 D c i k) (ec81416_4995_1_50 c) ec81416_4995_1_1650 (ec81416_4995_1_3115 D c i k ec81416_4995_1_1062 (ec81416_4995_1_50 c) (ec81416_4995_1_3044 D c i k) (ec81416_4995_1_3276 D c i k)))) (ec81416_4995_1_3115 D c i k ec81416_4995_1_297 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2712 D c i k) (ec81416_4995_1_3386 D c i k)) (ec81416_4995_1_2221 D c))

private theorem ec81416_4995_1_3685 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2039 ec81416_4995_1_2062) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3584 D c hc i k a (ec81416_4995_1_3425 D c i k)

private theorem ec81416_4995_1_3694 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1918 ec81416_4995_1_1957) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3663 D c i genericMarker k (ec81416_4995_1_3097 D c i k ec81416_4995_1_1953 Bool.true (nat_lit 17178820607) (ec81416_4995_1_3103 D c i k (ec81416_4995_1_2307 i) (ec81416_4995_1_2351 c i k) ec81416_4995_1_1679 ec81416_4995_1_1475 (ec81416_4995_1_3222 D c i k) (ec81416_4995_1_3094 D c i k ec81416_4995_1_746 (ec81416_4995_1_2351 c i k) (ec81416_4995_1_2868 D c i k) (ec81416_4995_1_3347 D c i k)) (ec81416_4995_1_3286 D c hc i genericMarker k a)))

private theorem ec81416_4995_1_3695 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2049 ec81416_4995_1_2073) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3612 D c hc i k a (ec81416_4995_1_3461 D c i k)

private theorem ec81416_4995_1_3697 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1937 ec81416_4995_1_2095) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_1937 ec81416_4995_1_2095 Bool.false Bool.false (ec81416_4995_1_3097 D c i k ec81416_4995_1_1925 Bool.false (nat_lit 1) (ec81416_4995_1_3102 D c i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_1309 ec81416_4995_1_1704 (ec81416_4995_1_3095 D c i k ec81416_4995_1_114 (ec81416_4995_1_2281 i) (ec81416_4995_1_2392 c i k) (ec81416_4995_1_3383 D c i k)) (ec81416_4995_1_3101 D c i k (ec81416_4995_1_2302 i) ec81416_4995_1_1690 (nat_lit 2) (ec81416_4995_1_3180 D c i k)) (ec81416_4995_1_2651 i))) (ec81416_4995_1_3672 D c i k)

private theorem ec81416_4995_1_3698 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2025 ec81416_4995_1_2042) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3592 D c i k (ec81416_4995_1_3533 D c i k)

private theorem ec81416_4995_1_3699 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_2068 ec81416_4995_1_2140) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3546 D c i k (ec81416_4995_1_3587 D c hc i k a)

private theorem ec81416_4995_1_3700 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) ec81416_4995_1_2176 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_2177 ec81416_4995_1_2176) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3031 D c i k ec81416_4995_1_2177 ec81416_4995_1_2176 Bool.true Bool.true (ec81416_4995_1_3699 D c hc i k a)

private theorem ec81416_4995_1_3703 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add ec81416_4995_1_2124 ec81416_4995_1_2137) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3529 D c i k (ec81416_4995_1_3627 D c i k)

private theorem ec81416_4995_1_3705 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1943 ec81416_4995_1_1947) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3671 D c i genericMarker k (ec81416_4995_1_3431 D c hc i genericMarker k a)

private theorem ec81416_4995_1_3707 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2038 ec81416_4995_1_2057) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3629 D c i k (ec81416_4995_1_3560 D c i k)

private theorem ec81416_4995_1_3708 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_1949 ec81416_4995_1_2100) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_1949 ec81416_4995_1_2100 Bool.false Bool.false (ec81416_4995_1_3123 D c i k ec81416_4995_1_1940 Bool.false (nat_lit 1) (ec81416_4995_1_3132 D c i k (ec81416_4995_1_2281 i) (ec81416_4995_1_2324 i) ec81416_4995_1_1310 ec81416_4995_1_1731 (ec81416_4995_1_3120 D c i k ec81416_4995_1_26 (ec81416_4995_1_2281 i) ec81416_4995_1_502 (ec81416_4995_1_3397 D c i k)) (ec81416_4995_1_3134 D c i k (ec81416_4995_1_2302 i) ec81416_4995_1_1713 (nat_lit 2) (ec81416_4995_1_3183 D c i k)) (ec81416_4995_1_2651 i))) (ec81416_4995_1_3682 D c i k)

private theorem ec81416_4995_1_3710 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2079 ec81416_4995_1_2155) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2079 ec81416_4995_1_2155 Bool.false Bool.true (ec81416_4995_1_3097 D c i k ec81416_4995_1_2076 Bool.false (nat_lit 1048575) (ec81416_4995_1_3102 D c i k (ec81416_4995_1_2266 c k) (ec81416_4995_1_2255 c k) ec81416_4995_1_1974 ec81416_4995_1_1615 (ec81416_4995_1_3105 D c i k (ec81416_4995_1_50 c) (ec81416_4995_1_2235 k) ec81416_4995_1_1632 ec81416_4995_1_1642 (ec81416_4995_1_3095 D c i k ec81416_4995_1_1042 (ec81416_4995_1_50 c) (ec81416_4995_1_3021 D c i k) (ec81416_4995_1_3274 D c i k)) (ec81416_4995_1_3095 D c i k ec81416_4995_1_1075 (ec81416_4995_1_2235 k) (ec81416_4995_1_3041 D c i k) (ec81416_4995_1_3258 D c i k))) (ec81416_4995_1_3094 D c i k ec81416_4995_1_984 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3015 D c i k) (ec81416_4995_1_3290 D c i k)) (ec81416_4995_1_2510 c hc k a))) (ec81416_4995_1_3685 D c hc i k a)

private theorem ec81416_4995_1_3711 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2092 ec81416_4995_1_2159) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_2092 ec81416_4995_1_2159 Bool.false Bool.true (ec81416_4995_1_3123 D c i k ec81416_4995_1_2085 Bool.false (nat_lit 1048575) (ec81416_4995_1_3132 D c i k (ec81416_4995_1_2266 c k) (ec81416_4995_1_2255 c k) ec81416_4995_1_1991 ec81416_4995_1_1640 (ec81416_4995_1_3125 D c i k (ec81416_4995_1_50 c) (ec81416_4995_1_2235 k) ec81416_4995_1_1652 ec81416_4995_1_1671 (ec81416_4995_1_3120 D c i k ec81416_4995_1_1062 (ec81416_4995_1_50 c) (ec81416_4995_1_3044 D c i k) (ec81416_4995_1_3276 D c i k)) (ec81416_4995_1_3120 D c i k ec81416_4995_1_1130 (ec81416_4995_1_2235 k) (ec81416_4995_1_3052 D c i k) (ec81416_4995_1_3261 D c i k))) (ec81416_4995_1_3115 D c i k ec81416_4995_1_1040 (ec81416_4995_1_2255 c k) (ec81416_4995_1_3037 D c i k) (ec81416_4995_1_3294 D c i k)) (ec81416_4995_1_2510 c hc k a))) (ec81416_4995_1_3695 D c hc i k a)

private theorem ec81416_4995_1_3715 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2126 ec81416_4995_1_2145) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3463 D c i k (ec81416_4995_1_3697 D c i k)

private theorem ec81416_4995_1_3716 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_1836 ec81416_4995_1_2144) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3465 D c i genericMarker k (ec81416_4995_1_3698 D c i k)

private theorem ec81416_4995_1_3717 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2117 ec81416_4995_1_2180) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3562 D c i k (ec81416_4995_1_3710 D c hc i k a)

private theorem ec81416_4995_1_3718 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) ec81416_4995_1_2192 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add ec81416_4995_1_2197 ec81416_4995_1_2192) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3100 D c i k ec81416_4995_1_2197 ec81416_4995_1_2192 Bool.true Bool.true (ec81416_4995_1_3717 D c hc i k a)

private theorem ec81416_4995_1_3719 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2168 ec81416_4995_1_2152) (Bool.or Bool.false Bool.false) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3646 D c i k (ec81416_4995_1_3708 D c i k)

private theorem ec81416_4995_1_3721 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2121 ec81416_4995_1_2185) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3600 D c i k (ec81416_4995_1_3711 D c hc i k a)

private theorem ec81416_4995_1_3724 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) ec81416_4995_1_2194 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add ec81416_4995_1_2200 ec81416_4995_1_2194) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3124 D c i k ec81416_4995_1_2200 ec81416_4995_1_2194 Bool.true Bool.true (ec81416_4995_1_3721 D c hc i k a)

private theorem ec81416_4995_1_3731 :
    ∀ (i : Nat) (k : Real), (@LE.le Real Real.instLE (ec81416_4995_1_2259 i k) (ec81416_4995_1_2267 i) → False) → @LT.lt Real Real.instLT (ec81416_4995_1_2267 i) (ec81416_4995_1_2259 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2373 i k

private theorem ec81416_4995_1_3733 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_741) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2219 D c

private theorem ec81416_4995_1_3737 :
    ∀ (i : Nat) (k : Real), (@LE.le Real Real.instLE (ec81416_4995_1_2321 i k) (ec81416_4995_1_2300 i) → False) → @LT.lt Real Real.instLT (ec81416_4995_1_2300 i) (ec81416_4995_1_2321 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2461 i k

private theorem ec81416_4995_1_3740 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_1952 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_1511 ec81416_4995_1_1952) (Bool.or Bool.false Bool.true) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3300 i k

private theorem ec81416_4995_1_3751 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_4995_1_188 (ec81416_4995_1_2408 i k)) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) Bool.true → @LE.le Real Real.instLE (ec81416_4995_1_2245 i) k :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3107 i k

private theorem ec81416_4995_1_3752 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_1567 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.mul (Nat.succ (nat_lit 4)) ec81416_4995_1_1567) Bool.true :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2907 i k

private theorem ec81416_4995_1_3754 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348274528111636334567940) ec81416_4995_1_765 (ec81416_4995_1_2874 i k)) (Nat.add ec81416_4995_1_2123 ec81416_4995_1_2135) Bool.true → @LT.lt Real Real.instLT (ec81416_4995_1_2288 i) (ec81416_4995_1_2276 i k) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3334 i k

private theorem ec81416_4995_1_3757 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) ec81416_4995_1_890 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) (Nat.add ec81416_4995_1_1070 ec81416_4995_1_890) (Bool.or Bool.false Bool.true) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3153 i k

private theorem ec81416_4995_1_3761 :
    ∀ (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2300 i) (ec81416_4995_1_2321 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_1156 ec81416_4995_1_995) Bool.true :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3278 i k

private theorem ec81416_4995_1_3765 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4995_1_174 D)) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2218 D c

private theorem ec81416_4995_1_3766 :
    ∀ (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_2135 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_2123 ec81416_4995_1_2135) (Bool.or Bool.true Bool.true) :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3473 i k

private theorem ec81416_4995_1_3768 :
    ∀ (i : Nat) (k : Real), @LT.lt Real Real.instLT (ec81416_4995_1_2267 i) (ec81416_4995_1_2259 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2454 i k) (Nat.add ec81416_4995_1_587 ec81416_4995_1_610) Bool.true :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3072 i k

private theorem ec81416_4995_1_3779 :
    ∀ (D i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2698 D i k

private theorem ec81416_4995_1_3783 :
    ∀ (D i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_370 (nat_lit 1)) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3047 D i k

private theorem ec81416_4995_1_3788 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2695 D i k

private theorem ec81416_4995_1_3793 :
    ∀ (D i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2703 D i k

private theorem ec81416_4995_1_3795 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2689 D i k

private theorem ec81416_4995_1_3796 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2602 D i k

private theorem ec81416_4995_1_3797 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_140 ec81416_4995_1_829 :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2952 D i k

private theorem ec81416_4995_1_3801 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_191 (ec81416_4995_1_2475 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2810 D i k

private theorem ec81416_4995_1_3805 :
    ∀ (D i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2613 D i k

private theorem ec81416_4995_1_3806 :
    ∀ (D i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) ec81416_4995_1_153 ec81416_4995_1_477 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_477) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2710 D i k

private theorem ec81416_4995_1_3808 :
    ∀ (D i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2607 D i k

private theorem ec81416_4995_1_3816 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_370 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2596 D i k

private theorem ec81416_4995_1_3817 :
    ∀ (D i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) (Nat.add k_1 l) Bool.true :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2694 D i k

private theorem ec81416_4995_1_3818 :
    ∀ (D i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) (Nat.add k_1 l) Bool.true :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2611 D i k

private theorem ec81416_4995_1_3819 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_317 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2687 D i k

private theorem ec81416_4995_1_3825 :
    ∀ (D i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_317 (nat_lit 1)) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3148 D i k

private theorem ec81416_4995_1_3831 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_317 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2692 D i k

private theorem ec81416_4995_1_3832 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2603 D i k

private theorem ec81416_4995_1_3834 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_145 (ec81416_4995_1_2468 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3025 D i k

private theorem ec81416_4995_1_3839 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_217 (ec81416_4995_1_2534 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2922 D i k

private theorem ec81416_4995_1_3841 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2595 D i k

private theorem ec81416_4995_1_3842 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_370 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2600 D i k

private theorem ec81416_4995_1_3843 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2843 D c i k

private theorem ec81416_4995_1_3846 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_118 (ec81416_4995_1_2406 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3218 D c i k

private theorem ec81416_4995_1_3849 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_661 (ec81416_4995_1_2769 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3157 D c i k

private theorem ec81416_4995_1_3854 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3005 D c i k

private theorem ec81416_4995_1_3858 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1113 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3024 D c i k

private theorem ec81416_4995_1_3859 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3123 D c i k

private theorem ec81416_4995_1_3860 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_909 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2990 D c i k

private theorem ec81416_4995_1_3864 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2847 D c i k

private theorem ec81416_4995_1_3867 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2852 D c i k

private theorem ec81416_4995_1_3869 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_900 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2986 D c i k

private theorem ec81416_4995_1_3870 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 ec81416_4995_1_686) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3144 D c i k

private theorem ec81416_4995_1_3871 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2998 D c i k

private theorem ec81416_4995_1_3872 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3100 D c i k

private theorem ec81416_4995_1_3873 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3092 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3103 D c i k

private theorem ec81416_4995_1_3876 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2997 D c i k

private theorem ec81416_4995_1_3885 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2851 D c i k

private theorem ec81416_4995_1_3886 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1113 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3023 D c i k

private theorem ec81416_4995_1_3890 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2756 D c i genericMarker

private theorem ec81416_4995_1_3892 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2848 D c i k

private theorem ec81416_4995_1_3893 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_131 ec81416_4995_1_1111 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3299 D c i k

private theorem ec81416_4995_1_3895 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3124 D c i k

private theorem ec81416_4995_1_3897 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3239 D c i k

private theorem ec81416_4995_1_3899 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_900 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2987 D c i k

private theorem ec81416_4995_1_3900 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) ec81416_4995_1_763 ec81416_4995_1_966 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_763) (Nat.mul n ec81416_4995_1_966) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2862 D c i k

private theorem ec81416_4995_1_3901 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_900 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3310 D c i k

private theorem ec81416_4995_1_3903 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_909 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2991 D c i k

private theorem ec81416_4995_1_3904 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_748 (ec81416_4995_1_2854 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3236 D c i k

private theorem ec81416_4995_1_3905 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2993 D c i k

private theorem ec81416_4995_1_3907 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_725 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2838 D c i k

private theorem ec81416_4995_1_3908 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2996 D c i k

private theorem ec81416_4995_1_3909 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_743 (ec81416_4995_1_2855 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3237 D c i k

private theorem ec81416_4995_1_3910 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2831 D c i k

private theorem ec81416_4995_1_3911 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_326 (ec81416_4995_1_2686 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3202 D c i k

private theorem ec81416_4995_1_3921 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3033 D c i k

private theorem ec81416_4995_1_3922 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_503 (ec81416_4995_1_2719 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3188 D c i k

private theorem ec81416_4995_1_3923 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3004 D c i k

private theorem ec81416_4995_1_3924 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3031 D c i k

private theorem ec81416_4995_1_3925 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_696 (ec81416_4995_1_2786 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3254 D c i k

private theorem ec81416_4995_1_3926 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3003 D c i k

private theorem ec81416_4995_1_3928 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3002 D c i k

private theorem ec81416_4995_1_3929 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2755 D c i genericMarker

private theorem ec81416_4995_1_3931 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650599933081496592238772516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650599933081496592238772516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650599933081496592238772516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1208 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3095 D c i k

private theorem ec81416_4995_1_3941 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2845 D c i k

private theorem ec81416_4995_1_3942 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) ec81416_4995_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 ec81416_4995_1_503) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3187 D c i k

private theorem ec81416_4995_1_3944 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) ec81416_4995_1_153 ec81416_4995_1_781 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_781) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2859 D c i k

private theorem ec81416_4995_1_3945 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3092 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3097 D c i k

private theorem ec81416_4995_1_3946 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3035 D c i k

private theorem ec81416_4995_1_3947 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) (ec81416_4995_1_2230 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 ec81416_4995_1_661) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3158 D c i k

private theorem ec81416_4995_1_3949 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_184 (ec81416_4995_1_2670 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3209 D c i k

private theorem ec81416_4995_1_3950 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_2058 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_1965 ec81416_4995_1_2058) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3328 D c i genericMarker k

private theorem ec81416_4995_1_3951 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2316 c i k) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3219 c hc i k a

private theorem ec81416_4995_1_3952 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4995_1_2245 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_2245 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) k) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_2742 D c i genericMarker k

private theorem ec81416_4995_1_3953 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) ec81416_4995_1_1605 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2889 i k) (Nat.add ec81416_4995_1_1585 ec81416_4995_1_1605) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) ↦ ec81416_4995_1_3517 D c i genericMarker k

private theorem ec81416_4995_1_3955 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2353 i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2353 i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3361 D c i genericMarker k a

private theorem ec81416_4995_1_3956 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → @LT.lt Real Real.instLT (ec81416_4995_1_2288 i) (ec81416_4995_1_2276 i k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_2259 i k) (ec81416_4995_1_2267 i) → False :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ ec81416_4995_1_3197 D c i genericMarker k a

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

private theorem ec81416_4995_1_3963 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4995_1_3792 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec81416_4995_1_3804 D i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ ec81416_4995_1_154 (ec81416_4995_1_3792 D i k) (ec81416_4995_1_3804 D i k) (ec81416_4995_1_3959 D c hc i k a h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1267650599933081496592238772516) ec81416_4995_1_1208 (ec81416_4995_1_3090 D c i k) (Nat.add ec81416_4995_1_2207 ec81416_4995_1_2211) (ec81416_4995_1_3792 D i k) (ec81416_4995_1_2374 D i k) ec81416_4995_1_1348 (Nat.mul (nat_lit 2) ec81416_4995_1_1564) (ec81416_4995_1_3384 D c i k) (ec81416_4995_1_3098 D c i k (ec81416_4995_1_3804 D i k) ec81416_4995_1_1564 (nat_lit 2) (ec81416_4995_1_3931 D c i k ec81416_4995_1_899 (ec81416_4995_1_3804 D i k) (ec81416_4995_1_2976 D c i k) (ec81416_4995_1_3313 D c i k))) (nat_lit 262143) ((by decide +kernel)) (ec81416_4995_1_3872 D c i k ec81416_4995_1_2207 ec81416_4995_1_2211 Bool.true Bool.true (ec81416_4995_1_3872 D c i k ec81416_4995_1_2182 ec81416_4995_1_2190 Bool.true Bool.false (ec81416_4995_1_3872 D c i k ec81416_4995_1_1961 ec81416_4995_1_2169 Bool.true Bool.true (ec81416_4995_1_3872 D c i k ec81416_4995_1_1782 ec81416_4995_1_1330 Bool.true Bool.true (ec81416_4995_1_3945 D c i k ec81416_4995_1_1766 Bool.true (nat_lit 15) (ec81416_4995_1_3535 D c i k (ec81416_4995_1_3957 D c i k h))) (ec81416_4995_1_3945 D c i k ec81416_4995_1_1272 Bool.true (nat_lit 316912649983270373804442910719) (ec81416_4995_1_3873 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_1245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_3092 D c i k)) (ec81416_4995_1_3395 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_4995_1_3716 D c i genericMarker k)) (ec81416_4995_1_3715 D c i k)) (ec81416_4995_1_3718 D c hc i k a (ec81416_4995_1_3872 D c i k ec81416_4995_1_2134 ec81416_4995_1_2162 Bool.true Bool.true (ec81416_4995_1_3427 D c i genericMarker k (ec81416_4995_1_3527 D c i k (ec81416_4995_1_3945 D c i k ec81416_4995_1_1891 Bool.true (nat_lit 17178820607) (ec81416_4995_1_3873 D c i k (ec81416_4995_1_3798 c i k) (ec81416_4995_1_3774 D i k) ec81416_4995_1_1483 ec81416_4995_1_1506 (ec81416_4995_1_3931 D c i k ec81416_4995_1_746 (ec81416_4995_1_3798 c i k) (ec81416_4995_1_2868 D c i k) (ec81416_4995_1_3347 D c i k)) (ec81416_4995_1_3094 D c i k ec81416_4995_1_784 (ec81416_4995_1_3774 D i k) (ec81416_4995_1_2911 D c i k) (ec81416_4995_1_3341 D c i k)) (ec81416_4995_1_3958 D c hc i k a h))))) (ec81416_4995_1_3872 D c i k ec81416_4995_1_2000 ec81416_4995_1_2116 Bool.true Bool.true (ec81416_4995_1_3945 D c i k ec81416_4995_1_1997 Bool.true (nat_lit 262127) (ec81416_4995_1_3654 D c i k (ec81416_4995_1_3960 D c hc i k a h))) (ec81416_4995_1_3694 D c hc i genericMarker k a))))))

private theorem ec81416_4995_1_4086 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k) → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 329849196485456) ec81416_4995_1_785 (Nat.add ec81416_4995_1_2132 ec81416_4995_1_2174)) Bool.true → False :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 329849196485456) ec81416_4995_1_785 (ec81416_4995_1_2871 D c i k) (Nat.add ec81416_4995_1_2132 ec81416_4995_1_2174) (ec81416_4995_1_4085_q846 D c hc i genericMarker k a h h_1)

private theorem ec81416_4995_1_4087 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k) → False :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k)) ↦ ec81416_4995_1_4086 D c hc i genericMarker k a h h_1 ((by decide +kernel))

private theorem ec81416_4995_1_4092 :
    ∀ (D i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3793 D i k

private theorem ec81416_4995_1_4094 :
    ∀ (D i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3779 D i k

private theorem ec81416_4995_1_4096 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3796 D i k

private theorem ec81416_4995_1_4097 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3841 D i k

private theorem ec81416_4995_1_4099 :
    ∀ (D i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_317 (nat_lit 1)) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3825 D i k

private theorem ec81416_4995_1_4100 :
    ∀ (D i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_370 (nat_lit 1)) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3783 D i k

private theorem ec81416_4995_1_4101 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_145 (ec81416_4995_1_2468 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3834 D i k

private theorem ec81416_4995_1_4104 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_370 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3842 D i k

private theorem ec81416_4995_1_4105 :
    ∀ (D i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) ec81416_4995_1_153 ec81416_4995_1_477 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_477) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3806 D i k

private theorem ec81416_4995_1_4114 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3788 D i k

private theorem ec81416_4995_1_4115 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_317 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3819 D i k

private theorem ec81416_4995_1_4117 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_140 ec81416_4995_1_829 :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3797 D i k

private theorem ec81416_4995_1_4118 :
    ∀ (D i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2691 D i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2691 D i k) (Nat.add k_1 l) Bool.true :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3817 D i k

private theorem ec81416_4995_1_4121 :
    ∀ (D i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3808 D i k

private theorem ec81416_4995_1_4124 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_370 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3816 D i k

private theorem ec81416_4995_1_4125 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_217 (ec81416_4995_1_2534 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3839 D i k

private theorem ec81416_4995_1_4126 :
    ∀ (D i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3805 D i k

private theorem ec81416_4995_1_4128 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) ec81416_4995_1_191 (ec81416_4995_1_2475 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3801 D i k

private theorem ec81416_4995_1_4129 :
    ∀ (D i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3795 D i k

private theorem ec81416_4995_1_4132 :
    ∀ (D i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3832 D i k

private theorem ec81416_4995_1_4133 :
    ∀ (D i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2594 D i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2594 D i k) (Nat.add k_1 l) Bool.true :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3818 D i k

private theorem ec81416_4995_1_4135 :
    ∀ (D i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_317 d) :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3831 D i k

private theorem ec81416_4995_1_4136 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3941 D c i k

private theorem ec81416_4995_1_4137 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3876 D c i k

private theorem ec81416_4995_1_4138 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3924 D c i k

private theorem ec81416_4995_1_4139 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3926 D c i k

private theorem ec81416_4995_1_4140 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) ec81416_4995_1_763 ec81416_4995_1_966 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_763) (Nat.mul n ec81416_4995_1_966) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3900 D c i k

private theorem ec81416_4995_1_4141 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3854 D c i k

private theorem ec81416_4995_1_4142 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3843 D c i k

private theorem ec81416_4995_1_4143 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3946 D c i k

private theorem ec81416_4995_1_4144 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_1113 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3858 D c i k

private theorem ec81416_4995_1_4145 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) ec81416_4995_1_153 ec81416_4995_1_781 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_781) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3944 D c i k

private theorem ec81416_4995_1_4146 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3908 D c i k

private theorem ec81416_4995_1_4147 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_748 (ec81416_4995_1_2854 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3904 D c i k

private theorem ec81416_4995_1_4148 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_900 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3901 D c i k

private theorem ec81416_4995_1_4149 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_743 (ec81416_4995_1_2855 D c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3909 D c i k

private theorem ec81416_4995_1_4150 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) (ec81416_4995_1_2230 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 ec81416_4995_1_661) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3947 D c i k

private theorem ec81416_4995_1_4151 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_184 (ec81416_4995_1_2670 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3949 D c i k

private theorem ec81416_4995_1_4152 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_900 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3899 D c i k

private theorem ec81416_4995_1_4153 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2985 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3905 D c i k

private theorem ec81416_4995_1_4154 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) ec81416_4995_1_696 (ec81416_4995_1_2786 c i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3925 D c i k

private theorem ec81416_4995_1_4155 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3892 D c i k

private theorem ec81416_4995_1_4157 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) ec81416_4995_1_131 ec81416_4995_1_1111 :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3893 D c i k

private theorem ec81416_4995_1_4158 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_909 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3903 D c i k

private theorem ec81416_4995_1_4159 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 (nat_lit 1)) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3897 D c i k

private theorem ec81416_4995_1_4161 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3864 D c i k

private theorem ec81416_4995_1_4162 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2985 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3928 D c i k

private theorem ec81416_4995_1_4163 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_326 (ec81416_4995_1_2686 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3911 D c i k

private theorem ec81416_4995_1_4164 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_503 (ec81416_4995_1_2719 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3922 D c i k

private theorem ec81416_4995_1_4165 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_661 (ec81416_4995_1_2769 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3849 D c i k

private theorem ec81416_4995_1_4166 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3871 D c i k

private theorem ec81416_4995_1_4167 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2988 D c i k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2988 D c i k) (Nat.add k_1 l) Bool.true :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3923 D c i k

private theorem ec81416_4995_1_4169 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) ec81416_4995_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 ec81416_4995_1_503) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3942 D c i k

private theorem ec81416_4995_1_4170 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_3027 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3027 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3921 D c i k

private theorem ec81416_4995_1_4171 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_725 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3907 D c i k

private theorem ec81416_4995_1_4172 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3885 D c i k

private theorem ec81416_4995_1_4173 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3859 D c i k

private theorem ec81416_4995_1_4174 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 ec81416_4995_1_686) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3870 D c i k

private theorem ec81416_4995_1_4175 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309475269940474150144441240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309475269940474150144441240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309475269940474150144441240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_1113 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3886 D c i k

private theorem ec81416_4995_1_4176 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2834 D c i k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2834 D c i k) (Nat.add k_1 l) Bool.false :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3867 D c i k

private theorem ec81416_4995_1_4177 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_3890 D c i genericMarker

private theorem ec81416_4995_1_4178 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) ec81416_4995_1_118 (ec81416_4995_1_2406 i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3846 D c i k

private theorem ec81416_4995_1_4179 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329848979468800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329848979468800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329848979468800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_725 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3910 D c i k

private theorem ec81416_4995_1_4180 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_3119 D c i k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3895 D c i k

private theorem ec81416_4995_1_4181 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_909 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3860 D c i k

private theorem ec81416_4995_1_4182 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820650400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820650400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820650400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_900 d) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3869 D c i k

private theorem ec81416_4995_1_4183 :
    ∀ (D : Nat) (c : Real) (i : Nat) (k : Real), Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (ec81416_4995_1_3771 c i k) (ec81416_4995_1_3792 D i k) :=
  fun (D : Nat) (c : Real) (i : Nat) (k : Real) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ ec81416_4995_1_3957 D c i k h

private theorem ec81416_4995_1_4184 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat) (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3771 c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_3792 D i k)) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ ec81416_4995_1_3958 D c hc i k a h

private theorem ec81416_4995_1_4185 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → False :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) (h : Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec81416_4995_1_3804 D i k) (ec81416_4995_1_2278 i) (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_3804 D i k) (ec81416_4995_1_2278 i)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 309475269940474150144441240) ec81416_4995_1_1113 (ec81416_4995_1_3020 D c i k) (Nat.add ec81416_4995_1_2202 ec81416_4995_1_2204) (ec81416_4995_1_4138 D c i k ec81416_4995_1_2202 ec81416_4995_1_2204 Bool.true Bool.true (ec81416_4995_1_4138 D c i k ec81416_4995_1_2146 ec81416_4995_1_2186 Bool.true Bool.false (ec81416_4995_1_3514 D c i genericMarker k (ec81416_4995_1_4138 D c i k ec81416_4995_1_1729 ec81416_4995_1_1984 Bool.true Bool.false (ec81416_4995_1_4143 D c i k ec81416_4995_1_1705 Bool.true (nat_lit 15) (ec81416_4995_1_3030 D c i k (ec81416_4995_1_4112 c i k) (ec81416_4995_1_4127 D i k) ec81416_4995_1_1179 ec81416_4995_1_1231 (ec81416_4995_1_4175 D c i k ec81416_4995_1_54 (ec81416_4995_1_4112 c i k) ec81416_4995_1_522 (ec81416_4995_1_3348 D c i k)) (ec81416_4995_1_4144 D c i k ec81416_4995_1_196
    (ec81416_4995_1_4127 D i k) (ec81416_4995_1_2545 c i k) (ec81416_4995_1_3340 D c i k)) (ec81416_4995_1_4183 D c i k h))) (ec81416_4995_1_3419 D c i k))) (ec81416_4995_1_3703 D c i k)) (ec81416_4995_1_3700 D c hc i k a (ec81416_4995_1_3599 D c i genericMarker k (ec81416_4995_1_3625 D c i genericMarker k (ec81416_4995_1_4138 D c i k ec81416_4995_1_1916 ec81416_4995_1_1889 Bool.false Bool.false (ec81416_4995_1_4143 D c i k ec81416_4995_1_1904 Bool.false (nat_lit 15) (ec81416_4995_1_4170 D c i k (ec81416_4995_1_4102 D i k) (ec81416_4995_1_2278 i) ec81416_4995_1_1461 ec81416_4995_1_1578 (ec81416_4995_1_4175 D c i k ec81416_4995_1_822 (ec81416_4995_1_4102 D i k) (ec81416_4995_1_2913 D c i k) (ec81416_4995_1_3283 D c i k)) (ec81416_4995_1_4144 D c i k ec81416_4995_1_1043 (ec81416_4995_1_2278 i) (ec81416_4995_1_2982 D c i k) (ec81416_4995_1_3167 D c i k)) h_1)) (ec81416_4995_1_4143 D c i k ec81416_4995_1_1881 Bool.false (nat_lit 1048543) (ec81416_4995_1_4170 D c i k (ec81416_4995_1_2272 i) (ec81416_4995_1_2235 k) ec81416_4995_1_1395 ec81416_4995_1_1555 (ec81416_4995_1_4175 D c i k ec81416_4995_1_685 (ec81416_4995_1_2272 i) (ec81416_4995_1_2817 D c i k) (ec81416_4995_1_3311 D c i k)) (ec81416_4995_1_3230 D c i k) (ec81416_4995_1_3952 D c i genericMarker k (ec81416_4995_1_3751 i k (ec81416_4995_1_3757 i k (ec81416_4995_1_3768 i k (ec81416_4995_1_3731 i k (ec81416_4995_1_3956 D c i genericMarker k a (ec81416_4995_1_3754 i k (ec81416_4995_1_3766 i k (ec81416_4995_1_3950 D c i genericMarker k
    (ec81416_4995_1_3740 i k (ec81416_4995_1_3953 D c i genericMarker k (ec81416_4995_1_3752 i k (ec81416_4995_1_3761 i k (ec81416_4995_1_3737 i k (ec81416_4995_1_3954_q846 D c i genericMarker k a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 329848979468800) ec81416_4995_1_725 (ec81416_4995_1_2823 D c i k) (Nat.add ec81416_4995_1_2065 ec81416_4995_1_2156) (ec81416_4995_1_2328 i) (ec81416_4995_1_4091 i k) (Nat.add ec81416_4995_1_1121 ec81416_4995_1_1041) (ec81416_4995_1_754 ec81416_4995_1_37) (ec81416_4995_1_4172 D c i k (ec81416_4995_1_2299 i) ec81416_4995_1_815 ec81416_4995_1_1121 ec81416_4995_1_1041 (ec81416_4995_1_4174 D c i k) (ec81416_4995_1_4140 D c i k (nat_lit 8) (ec81416_4995_1_4169 D c i k))) (ec81416_4995_1_4171 D c i k ec81416_4995_1_37 (ec81416_4995_1_4091 i k) ec81416_4995_1_441 (ec81416_4995_1_4178 D c i k)) (nat_lit 399) ((by decide +kernel)) (ec81416_4995_1_4155 D c i k ec81416_4995_1_2065 ec81416_4995_1_2156 Bool.true Bool.true (ec81416_4995_1_4155 D c i k ec81416_4995_1_1699 ec81416_4995_1_1901 Bool.true Bool.true (ec81416_4995_1_4155 D c i k ec81416_4995_1_1453 ec81416_4995_1_873 Bool.true Bool.true (ec81416_4995_1_4142 D c i k ec81416_4995_1_1427 Bool.true (nat_lit 786463) (ec81416_4995_1_4161 D c i k ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_1045 ec81416_4995_1_811 (ec81416_4995_1_4136 D c i k ec81416_4995_1_763 ec81416_4995_1_988 (nat_lit 100) (ec81416_4995_1_4171 D c i k ec81416_4995_1_503 ec81416_4995_1_763 (ec81416_4995_1_2719 D i k)
    (ec81416_4995_1_3172 D c i k))) (ec81416_4995_1_4145 D c i k (nat_lit 70) (ec81416_4995_1_4159 D c i k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec81416_4995_1_4142 D c i k ec81416_4995_1_799 Bool.true (nat_lit 54974215616319) (ec81416_4995_1_4161 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_781 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_4160 D c i k)) (ec81416_4995_1_4159 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_4995_1_4155 D c i k ec81416_4995_1_1620 ec81416_4995_1_1384 Bool.true Bool.false (ec81416_4995_1_4142 D c i k ec81416_4995_1_1589 Bool.true (nat_lit 26213999) (ec81416_4995_1_4161 D c i k (ec81416_4995_1_4088 D c) (ec81416_4995_1_2299 i) ec81416_4995_1_1072 ec81416_4995_1_1121 (ec81416_4995_1_4171 D c i k ec81416_4995_1_661 (ec81416_4995_1_4088 D c) (ec81416_4995_1_2769 D i k) (ec81416_4995_1_3147 D c i k)) (ec81416_4995_1_4174 D c i k) (ec81416_4995_1_3929 D c i genericMarker))) (ec81416_4995_1_4142 D c i k ec81416_4995_1_1347 Bool.false (nat_lit 27487345049599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_4160 D c i k) ec81416_4995_1_270 ec81416_4995_1_741 ec81416_4995_1_824 ec81416_4995_1_878 (ec81416_4995_1_4136 D c i k ec81416_4995_1_153 ec81416_4995_1_764 (nat_lit 2) (ec81416_4995_1_4171 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 329848979468800))
    (ec81416_4995_1_3232 D c i k))) (ec81416_4995_1_4179 D c i k ec81416_4995_1_184 ec81416_4995_1_741 (ec81416_4995_1_4113 D i k) (ec81416_4995_1_4163 D c i k)) ec81416_4995_1_969)))) (ec81416_4995_1_4155 D c i k ec81416_4995_1_1930 ec81416_4995_1_2111 Bool.false Bool.true (ec81416_4995_1_4155 D c i k ec81416_4995_1_1533 ec81416_4995_1_1562 Bool.false Bool.false (ec81416_4995_1_4142 D c i k ec81416_4995_1_1493 Bool.false (nat_lit 26213974) (ec81416_4995_1_4176 D c i k ec81416_4995_1_777 (ec81416_4995_1_4088 D c) ec81416_4995_1_933 ec81416_4995_1_1071 (ec81416_4995_1_4136 D c i k ec81416_4995_1_741 ec81416_4995_1_880 (nat_lit 1048576) (ec81416_4995_1_4171 D c i k ec81416_4995_1_184 ec81416_4995_1_741 (ec81416_4995_1_4113 D i k) (ec81416_4995_1_4163 D c i k))) (ec81416_4995_1_4150 D c i k) (ec81416_4995_1_3733 D c))) (ec81416_4995_1_4142 D c i k ec81416_4995_1_1519 Bool.false (nat_lit 24) (ec81416_4995_1_4176 D c i k (ec81416_4995_1_245 D) (ec81416_4995_1_4088 D c) ec81416_4995_1_991 ec81416_4995_1_1071 (ec81416_4995_1_4136 D c i k (ec81416_4995_1_174 D) ec81416_4995_1_956 (nat_lit 1048576) (ec81416_4995_1_4171 D c i k ec81416_4995_1_326 (ec81416_4995_1_174 D) (ec81416_4995_1_4108 D i k) (ec81416_4995_1_4164 D c i k))) (ec81416_4995_1_4150 D c i k) (ec81416_4995_1_3765 D c)))) (ec81416_4995_1_4155 D c i k ec81416_4995_1_1695 ec81416_4995_1_2031 Bool.true Bool.true (ec81416_4995_1_4142 D c i k ec81416_4995_1_1673 Bool.true (nat_lit 399) (ec81416_4995_1_4161 D c i k (ec81416_4995_1_3764 i k)
    (ec81416_4995_1_3760 i k) ec81416_4995_1_1066 ec81416_4995_1_1294 (ec81416_4995_1_4136 D c i k (ec81416_4995_1_4090 i k) ec81416_4995_1_1046 (nat_lit 65536) (ec81416_4995_1_4171 D c i k ec81416_4995_1_540 (ec81416_4995_1_4090 i k) (ec81416_4995_1_4098 D i k) (ec81416_4995_1_4165 D c i k))) (ec81416_4995_1_4172 D c i k (ec81416_4995_1_4091 i k) ec81416_4995_1_292 ec81416_4995_1_797 ec81416_4995_1_806 (ec81416_4995_1_4179 D c i k ec81416_4995_1_37 (ec81416_4995_1_4091 i k) ec81416_4995_1_441 (ec81416_4995_1_4178 D c i k)) (ec81416_4995_1_4145 D c i k (nat_lit 1048576) (ec81416_4995_1_4159 D c i k))) (ec81416_4995_1_3955 D c i genericMarker k a))) (ec81416_4995_1_4155 D c i k ec81416_4995_1_1740 ec81416_4995_1_1776 Bool.false Bool.true (ec81416_4995_1_4142 D c i k ec81416_4995_1_1719 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4995_1_4160 D c i k) (ec81416_4995_1_4116 D i k) (ec81416_4995_1_3833 D i k) ec81416_4995_1_841 ec81416_4995_1_1478 (ec81416_4995_1_4171 D c i k ec81416_4995_1_118 (ec81416_4995_1_4116 D i k) (ec81416_4995_1_4089 i k) (ec81416_4995_1_4151 D c i k)) (ec81416_4995_1_4172 D c i k (ec81416_4995_1_174 D) (ec81416_4995_1_4090 i k) ec81416_4995_1_934 ec81416_4995_1_1027 (ec81416_4995_1_4179 D c i k ec81416_4995_1_326 (ec81416_4995_1_174 D) (ec81416_4995_1_4108 D i k) (ec81416_4995_1_4164 D c i k)) (ec81416_4995_1_4179 D c i k ec81416_4995_1_540 (ec81416_4995_1_4090 i k) (ec81416_4995_1_4098 D i k) (ec81416_4995_1_4165 D c i k)))
    (ec81416_4995_1_3962_q846 D c hc i genericMarker k a h))) (ec81416_4995_1_4142 D c i k ec81416_4995_1_1762 Bool.true (nat_lit 26214399) (ec81416_4995_1_4161 D c i k (ec81416_4995_1_2299 i) (ec81416_4995_1_4093 D i k) ec81416_4995_1_1120 ec81416_4995_1_1450 (ec81416_4995_1_4171 D c i k ec81416_4995_1_686 (ec81416_4995_1_2299 i) (ec81416_4995_1_2795 D c i k) (ec81416_4995_1_2829 D c i k)) (ec81416_4995_1_4172 D c i k (ec81416_4995_1_4116 D i k) ec81416_4995_1_826 ec81416_4995_1_861 ec81416_4995_1_1034 (ec81416_4995_1_4179 D c i k ec81416_4995_1_118 (ec81416_4995_1_4116 D i k) (ec81416_4995_1_4089 i k) (ec81416_4995_1_4151 D c i k)) (ec81416_4995_1_4140 D c i k (nat_lit 3) (ec81416_4995_1_4169 D c i k))) (ec81416_4995_1_146 (nat_lit 3) (ec81416_4995_1_2272 i) (ec81416_4995_1_4130 D i k) (ec81416_4995_1_4177 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7378697629483820650400) ec81416_4995_1_900 (ec81416_4995_1_2981 D c i k) (Nat.add ec81416_4995_1_2165 ec81416_4995_1_2181) (ec81416_4995_1_2272 i) (ec81416_4995_1_4131 D i k) (ec81416_4995_1_915 ec81416_4995_1_576) (Nat.mul (nat_lit 8) ec81416_4995_1_1303) (ec81416_4995_1_4152 D c i k ec81416_4995_1_576 (ec81416_4995_1_2272 i) (ec81416_4995_1_2715 i) (ec81416_4995_1_3267 D c i k)) (ec81416_4995_1_4153 D c i k (ec81416_4995_1_4130 D i k) ec81416_4995_1_1303 (nat_lit 8) (ec81416_4995_1_4182 D c i k ec81416_4995_1_783 (ec81416_4995_1_4130 D i k) (ec81416_4995_1_2906 D c i k) (ec81416_4995_1_3192 D c i k)))
    (nat_lit 24) ((by decide +kernel)) (ec81416_4995_1_4162 D c i k ec81416_4995_1_2165 ec81416_4995_1_2181 Bool.true Bool.true (ec81416_4995_1_4162 D c i k ec81416_4995_1_2034 ec81416_4995_1_2105 Bool.true Bool.false (ec81416_4995_1_4162 D c i k ec81416_4995_1_1736 ec81416_4995_1_1771 Bool.true Bool.true (ec81416_4995_1_4137 D c i k ec81416_4995_1_1726 Bool.true (nat_lit 99) (ec81416_4995_1_4146 D c i k (ec81416_4995_1_4110 c i k) (ec81416_4995_1_4106 D i k) ec81416_4995_1_1204 ec81416_4995_1_1243 (ec81416_4995_1_4182 D c i k ec81416_4995_1_658 (ec81416_4995_1_4110 c i k) (ec81416_4995_1_2743 i) (ec81416_4995_1_3255 D c i k)) (ec81416_4995_1_4152 D c i k ec81416_4995_1_674 (ec81416_4995_1_4106 D i k) (ec81416_4995_1_4119 c i k) (ec81416_4995_1_4149 D c i k)) (ec81416_4995_1_4184 D c hc i k a h))) (ec81416_4995_1_4162 D c i k ec81416_4995_1_1054 ec81416_4995_1_1498 Bool.true Bool.true (ec81416_4995_1_4137 D c i k ec81416_4995_1_989 Bool.true (nat_lit 1844674407370955161529) (ec81416_4995_1_4146 D c i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_953 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_4168 D c i k)) (ec81416_4995_1_4148 D c i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec81416_4995_1_4146 D c i k ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_1018 ec81416_4995_1_990 (ec81416_4995_1_4153 D c i k ec81416_4995_1_763 ec81416_4995_1_976 (nat_lit 100) (ec81416_4995_1_4182 D c i k ec81416_4995_1_75 ec81416_4995_1_763 ec81416_4995_1_459
    (ec81416_4995_1_4157 D c i k))) (ec81416_4995_1_4139 D c i k ec81416_4995_1_153 ec81416_4995_1_953 (nat_lit 70) (ec81416_4995_1_4148 D c i k)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (ec81416_4995_1_3433 D c i k)) (ec81416_4995_1_3434 D c i genericMarker k (ec81416_4995_1_3406 D c hc i genericMarker k a (ec81416_4995_1_4162 D c i k ec81416_4995_1_1898 ec81416_4995_1_1682 Bool.true Bool.true (ec81416_4995_1_4137 D c i k ec81416_4995_1_1887 Bool.true (nat_lit 99) (ec81416_4995_1_4146 D c i k (ec81416_4995_1_4106 D i k) (ec81416_4995_1_4122 D i k) ec81416_4995_1_1229 ec81416_4995_1_1662 (ec81416_4995_1_4182 D c i k ec81416_4995_1_674 (ec81416_4995_1_4106 D i k) (ec81416_4995_1_4119 c i k) (ec81416_4995_1_4149 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_4168 D c i k) (ec81416_4995_1_4107 D i k) ec81416_4995_1_827 ec81416_4995_1_1283 ec81416_4995_1_1020 (ec81416_4995_1_4152 D c i k ec81416_4995_1_743 (ec81416_4995_1_4107 D i k) (ec81416_4995_1_2855 D c i k) (ec81416_4995_1_3214 D c i k)) (ec81416_4995_1_4139 D c i k ec81416_4995_1_763 ec81416_4995_1_1004 (nat_lit 1) (ec81416_4995_1_4152 D c i k ec81416_4995_1_75 ec81416_4995_1_763 ec81416_4995_1_459 (ec81416_4995_1_4157 D c i k)))) (ec81416_4995_1_3963 D c hc i genericMarker k a h))) (ec81416_4995_1_4137 D c i k ec81416_4995_1_1658 Bool.true (nat_lit 99) (ec81416_4995_1_4146 D c i k ec81416_4995_1_261 (ec81416_4995_1_4130 D i k) ec81416_4995_1_994 ec81416_4995_1_1322 (ec81416_4995_1_4153 D c i k ec81416_4995_1_153 ec81416_4995_1_955
    (nat_lit 18446744073709551616) (ec81416_4995_1_4182 D c i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820650400)) (ec81416_4995_1_3305 D c i k))) (ec81416_4995_1_3215 D c i k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4995_1_4130 D i k) ec81416_4995_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4995_1_4130 D i k) ec81416_4995_1_261) (ec81416_4995_1_4116 D i k) ec81416_4995_1_1008 (ec81416_4995_1_159 (ec81416_4995_1_4130 D i k) ec81416_4995_1_153 (ec81416_4995_1_3961_q846 D c hc i genericMarker k a h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 838886360) ec81416_4995_1_370 (ec81416_4995_1_2538 D i k) (Nat.add ec81416_4995_1_1400 ec81416_4995_1_1336) ec81416_4995_1_1008 (ec81416_4995_1_4116 D i k) (Nat.add ec81416_4995_1_584 ec81416_4995_1_751) (ec81416_4995_1_407 ec81416_4995_1_140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_4111 D i k) ec81416_4995_1_273 ec81416_4995_1_792 ec81416_4995_1_584 ec81416_4995_1_751 (ec81416_4995_1_4104 D i k ec81416_4995_1_83 ec81416_4995_1_273 ec81416_4995_1_437 (ec81416_4995_1_4117 D i k)) (ec81416_4995_1_4096 D i k ec81416_4995_1_763 ec81416_4995_1_700 (nat_lit 64) (ec81416_4995_1_4104 D i k ec81416_4995_1_191 ec81416_4995_1_763 (ec81416_4995_1_4134 D i k) (ec81416_4995_1_4097 D i k)))) (ec81416_4995_1_4124 D i k ec81416_4995_1_140 (ec81416_4995_1_4116 D i k) ec81416_4995_1_829
    (ec81416_4995_1_4128 D i k)) (nat_lit 99) ((by decide +kernel)) (ec81416_4995_1_4126 D i k ec81416_4995_1_1400 ec81416_4995_1_1336 Bool.true Bool.true (ec81416_4995_1_4126 D i k ec81416_4995_1_719 ec81416_4995_1_1098 Bool.false Bool.true (ec81416_4995_1_4121 D i k ec81416_4995_1_654 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_4111 D i k) ec81416_4995_1_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_554 (nat_lit 0) (ec81416_4995_1_4124 D i k ec81416_4995_1_83 ec81416_4995_1_273 ec81416_4995_1_437 (ec81416_4995_1_4117 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_4111 D i k)) ec81416_4995_1_529)) (ec81416_4995_1_4121 D i k ec81416_4995_1_1011 Bool.true (nat_lit 639) (ec81416_4995_1_4133 D i k ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_724 ec81416_4995_1_598 (ec81416_4995_1_4132 D i k ec81416_4995_1_763 ec81416_4995_1_713 (nat_lit 10) (ec81416_4995_1_4124 D i k ec81416_4995_1_191 ec81416_4995_1_763 (ec81416_4995_1_4134 D i k) (ec81416_4995_1_4097 D i k))) (ec81416_4995_1_4096 D i k ec81416_4995_1_153 ec81416_4995_1_468 (nat_lit 7) (ec81416_4995_1_4100 D i k)) ec81416_4995_1_2203))) (ec81416_4995_1_4126 D i k ec81416_4995_1_1055 ec81416_4995_1_672 Bool.true Bool.true (ec81416_4995_1_4121 D i k ec81416_4995_1_997 Bool.true (nat_lit 9) (ec81416_4995_1_4133 D i k ec81416_4995_1_250 (ec81416_4995_1_4103 D i k) ec81416_4995_1_559 ec81416_4995_1_691 (ec81416_4995_1_4132 D i k ec81416_4995_1_153 ec81416_4995_1_504
    (nat_lit 20971499) (ec81416_4995_1_4124 D i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838886360)) (ec81416_4995_1_3009 D i k))) (ec81416_4995_1_4096 D i k (ec81416_4995_1_4116 D i k) ec81416_4995_1_628 (nat_lit 10) (ec81416_4995_1_4104 D i k ec81416_4995_1_140 (ec81416_4995_1_4116 D i k) ec81416_4995_1_829 (ec81416_4995_1_4128 D i k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886280) ec81416_4995_1_317 (ec81416_4995_1_2675 D i k) (Nat.add ec81416_4995_1_1051 ec81416_4995_1_1709) ec81416_4995_1_250 (ec81416_4995_1_4103 D i k) (Nat.mul (nat_lit 20971499) ec81416_4995_1_477) (Nat.mul (nat_lit 10) ec81416_4995_1_564) (ec81416_4995_1_4105 D i k (nat_lit 20971499) (ec81416_4995_1_4099 D i k)) (ec81416_4995_1_4114 D i k (ec81416_4995_1_4116 D i k) ec81416_4995_1_564 (nat_lit 10) (ec81416_4995_1_4135 D i k ec81416_4995_1_7 (ec81416_4995_1_4116 D i k) ec81416_4995_1_466 (ec81416_4995_1_4101 D i k))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_4094 D i k ec81416_4995_1_1051 ec81416_4995_1_1709 Bool.true Bool.true (ec81416_4995_1_4092 D i k ec81416_4995_1_978 Bool.true (nat_lit 2) (ec81416_4995_1_4118 D i k ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_702 ec81416_4995_1_583 (ec81416_4995_1_4114 D i k ec81416_4995_1_763 ec81416_4995_1_640 (nat_lit 10) (ec81416_4995_1_4135 D i k ec81416_4995_1_145 ec81416_4995_1_763 (ec81416_4995_1_4095 D i k) (ec81416_4995_1_4125 D i k))) (ec81416_4995_1_4105 D i k
    (nat_lit 7) (ec81416_4995_1_4099 D i k)) ec81416_4995_1_2203)) (ec81416_4995_1_4094 D i k ec81416_4995_1_1057 ec81416_4995_1_1359 Bool.true Bool.false (ec81416_4995_1_4092 D i k ec81416_4995_1_971 Bool.true (nat_lit 9) (ec81416_4995_1_4118 D i k ec81416_4995_1_256 (ec81416_4995_1_2299 i) ec81416_4995_1_590 ec81416_4995_1_706 (ec81416_4995_1_4114 D i k ec81416_4995_1_153 ec81416_4995_1_450 (nat_lit 2097152) (ec81416_4995_1_4135 D i k (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886280)) (ec81416_4995_1_3111 D i k))) (ec81416_4995_1_4115 D i k ec81416_4995_1_217 (ec81416_4995_1_2299 i) (ec81416_4995_1_4123 D i k) (ec81416_4995_1_4129 D i k)) (ec81416_4995_1_3091 D c i genericMarker))) (ec81416_4995_1_4092 D i k ec81416_4995_1_1314 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_4120 D i k) (ec81416_4995_1_2299 i) (ec81416_4995_1_4093 D i k) ec81416_4995_1_692 ec81416_4995_1_996 (ec81416_4995_1_4135 D i k ec81416_4995_1_217 (ec81416_4995_1_2299 i) (ec81416_4995_1_4123 D i k) (ec81416_4995_1_4129 D i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_4120 D i k) (ec81416_4995_1_4116 D i k) ec81416_4995_1_826 ec81416_4995_1_537 ec81416_4995_1_675 (ec81416_4995_1_4115 D i k ec81416_4995_1_7 (ec81416_4995_1_4116 D i k) ec81416_4995_1_466 (ec81416_4995_1_4101 D i k)) (ec81416_4995_1_2696 D i k ec81416_4995_1_763 ec81416_4995_1_633 (nat_lit 3) (ec81416_4995_1_4115 D i k ec81416_4995_1_145 ec81416_4995_1_763
    (ec81416_4995_1_4095 D i k) (ec81416_4995_1_4125 D i k)))) (ec81416_4995_1_116 (nat_lit 3) (ec81416_4995_1_2272 i) (ec81416_4995_1_4130 D i k) (ec81416_4995_1_4177 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7378697629483820652800) ec81416_4995_1_909 (ec81416_4995_1_2980 D c i k) (Nat.add ec81416_4995_1_2166 ec81416_4995_1_2179) (ec81416_4995_1_2272 i) (ec81416_4995_1_4131 D i k) (ec81416_4995_1_924 ec81416_4995_1_535) (Nat.mul (nat_lit 8) ec81416_4995_1_1302) (ec81416_4995_1_4181 D c i k ec81416_4995_1_535 (ec81416_4995_1_2272 i) (ec81416_4995_1_2717 i) (ec81416_4995_1_3268 D c i k)) (ec81416_4995_1_3000 D c i k (ec81416_4995_1_4130 D i k) ec81416_4995_1_1302 (nat_lit 8) (ec81416_4995_1_4158 D c i k ec81416_4995_1_761 (ec81416_4995_1_4130 D i k) (ec81416_4995_1_2908 D c i k) (ec81416_4995_1_3191 D c i k))) (nat_lit 24) ((by decide +kernel)) Bool.true (ec81416_4995_1_3680 D c i k (ec81416_4995_1_3577 D c i genericMarker k (ec81416_4995_1_4166 D c i k ec81416_4995_1_2021 ec81416_4995_1_2074 Bool.true Bool.true (ec81416_4995_1_4166 D c i k ec81416_4995_1_1735 ec81416_4995_1_1712 Bool.true Bool.true (ec81416_4995_1_4141 D c i k ec81416_4995_1_1717 Bool.true (nat_lit 199) (ec81416_4995_1_4167 D c i k (ec81416_4995_1_4110 c i k) (ec81416_4995_1_4106 D i k) ec81416_4995_1_1214 ec81416_4995_1_1253 (ec81416_4995_1_4158 D c i k ec81416_4995_1_668 (ec81416_4995_1_4110 c i k) (ec81416_4995_1_2741 i) (ec81416_4995_1_4154 D c i k)) (ec81416_4995_1_4181 D c i k ec81416_4995_1_696
    (ec81416_4995_1_4106 D i k) (ec81416_4995_1_4109 c i k) (ec81416_4995_1_4147 D c i k)) (ec81416_4995_1_4184 D c hc i k a h))) (ec81416_4995_1_3568 D c i genericMarker k)) (ec81416_4995_1_4166 D c i k ec81416_4995_1_1896 ec81416_4995_1_1765 Bool.false Bool.true (ec81416_4995_1_4141 D c i k ec81416_4995_1_1886 Bool.false (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_4156 D c i k) (ec81416_4995_1_4106 D i k) (ec81416_4995_1_4122 D i k) ec81416_4995_1_1230 ec81416_4995_1_1663 (ec81416_4995_1_4158 D c i k ec81416_4995_1_696 (ec81416_4995_1_4106 D i k) (ec81416_4995_1_4109 c i k) (ec81416_4995_1_4147 D c i k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4995_1_4156 D c i k) (ec81416_4995_1_4107 D i k) ec81416_4995_1_827 ec81416_4995_1_1274 ec81416_4995_1_1015 (ec81416_4995_1_4181 D c i k ec81416_4995_1_748 (ec81416_4995_1_4107 D i k) (ec81416_4995_1_2854 D c i k) (ec81416_4995_1_3213 D c i k)) (ec81416_4995_1_2999 D c i k ec81416_4995_1_763 ec81416_4995_1_981 (nat_lit 1) (ec81416_4995_1_4181 D c i k ec81416_4995_1_17 ec81416_4995_1_763 ec81416_4995_1_499 (ec81416_4995_1_3298 D c i k)))) (ec81416_4995_1_165 (ec81416_4995_1_4127 D i k) (ec81416_4995_1_4102 D i k) (ec81416_4995_1_3959 D c hc i k a h) (ec81416_4995_1_3438 D c i k (ec81416_4995_1_4180 D c i k ec81416_4995_1_2210 ec81416_4995_1_2213 Bool.true Bool.true (ec81416_4995_1_4180 D c i k ec81416_4995_1_2187 ec81416_4995_1_2196 Bool.true Bool.false (ec81416_4995_1_3678 D c i genericMarker k
    (ec81416_4995_1_4180 D c i k ec81416_4995_1_1808 ec81416_4995_1_2151 Bool.true Bool.false (ec81416_4995_1_4173 D c i k ec81416_4995_1_1796 Bool.true (nat_lit 15) (ec81416_4995_1_3566 D c i k (ec81416_4995_1_4183 D c i k h))) (ec81416_4995_1_3707 D c i k))) (ec81416_4995_1_3719 D c i k)) (ec81416_4995_1_3724 D c hc i k a (ec81416_4995_1_4180 D c i k ec81416_4995_1_2138 ec81416_4995_1_2164 Bool.true Bool.true (ec81416_4995_1_3480 D c i genericMarker k (ec81416_4995_1_3576 D c i k (ec81416_4995_1_4173 D c i k ec81416_4995_1_1908 Bool.true (nat_lit 17178820607) (ec81416_4995_1_3416 D c i k (ec81416_4995_1_4184 D c hc i k a h))))) (ec81416_4995_1_4180 D c i k ec81416_4995_1_2012 ec81416_4995_1_2115 Bool.true Bool.true (ec81416_4995_1_4173 D c i k ec81416_4995_1_2007 Bool.true (nat_lit 262127) (ec81416_4995_1_3673 D c i k (ec81416_4995_1_3960 D c hc i k a h))) (ec81416_4995_1_3705 D c hc i genericMarker k a))))))))) (ec81416_4995_1_4141 D c i k ec81416_4995_1_1745 Bool.true (nat_lit 199) (ec81416_4995_1_4167 D c i k (ec81416_4995_1_2307 i) (ec81416_4995_1_4110 c i k) ec81416_4995_1_1355 ec81416_4995_1_1199 (ec81416_4995_1_4158 D c i k ec81416_4995_1_809 (ec81416_4995_1_2307 i) (ec81416_4995_1_2951 D c i k) (ec81416_4995_1_3164 D c i k)) (ec81416_4995_1_4181 D c i k ec81416_4995_1_668 (ec81416_4995_1_4110 c i k) (ec81416_4995_1_2741 i) (ec81416_4995_1_4154 D c i k)) (ec81416_4995_1_3286 D c hc i genericMarker k a)))))))))))))))) (ec81416_4995_1_4121 D i k ec81416_4995_1_574 Bool.true
    (nat_lit 209710509) (ec81416_4995_1_4133 D i k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_4111 D i k)) (ec81416_4995_1_4100 D i k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))))))))))))))))))))))))))))))))))) ((by decide +kernel))) (ec81416_4995_1_4087 D c hc i genericMarker k a h)

private theorem ec81416_4995_1_4186 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k) :=
  fun (D : Nat) (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) (k : Real) (a : ec81416_4995_1_13 ec81416_4995_1_153 k) ↦ @Classical.byContradiction (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) (ec81416_4995_1_4185 D c hc i genericMarker k a)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma high_polylog_q846_oai (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℝ, 1 ≤ k →
      (log ((k + log m) ^ 20)) ^ D + log (k ^ 2) ≤ c * k + slack m := by
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec81416_4995_1_62 (fun (m : Nat) ↦ ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → ec81416_4995_1_13 (ec81416_4995_1_236 (ec81416_4995_1_528 (Real.log (ec81416_4995_1_528 (ec81416_4995_1_236 k (ec81416_4995_1_4187 m)) ec81416_4995_1_144)) D) (Real.log (ec81416_4995_1_528 k ec81416_4995_1_96))) (ec81416_4995_1_236 (ec81416_4995_1_274 c k) (Real.sqrt (Real.sqrt (ec81416_4995_1_4187 m))))) (ec81416_4995_1_2107 D c) (ec81416_4995_1_4186 D c hc))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.high_polylog_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.high_polylog_q846_oai
