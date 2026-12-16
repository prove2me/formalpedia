-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23508_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:51:09.043502+00:00
-- url     : https://prove2.me/submissions/5e815b65-ce7e-48aa-b5c4-f32d96cf4ba5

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
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_f0.hex_3e.Def_OAIQ841OZ025
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y

end OAI.NumberTheory.Transcendence.Arith.Scl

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
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

namespace Engine

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_789 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_794 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_1252_1_378 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_803 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s ec53842_1252_1_378 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_826 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_4493 :
    ∀ (c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_4353 c) → @LE.le Real Real.instLE x (ec53842_1252_1_4353 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4505 :
    ∀ (c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_4353 c) (ec53842_1252_1_4353 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4527 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4537 :
    ∀ (c : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_4353 c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_4353 c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_4353 c)) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec53842_1252_1_4353 c) (nat_lit 1048576)

private theorem ec53842_1252_1_4630 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) n x → @LT.lt Real Real.instLT (ec53842_1252_1_4353 c) x :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4635 :
    ∀ (c : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c) → @LT.lt Real Real.instLT (ec53842_1252_1_4353 c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c)

private theorem ec53842_1252_1_4680 :
    ∀ (c : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Nat) ↦ ec53842_1252_1_4527 c (nat_lit 2)

private theorem ec53842_1252_1_4703 :
    ∀ (c : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 2) x → @LT.lt Real Real.instLT (ec53842_1252_1_4353 c) x :=
  fun (c : Nat) ↦ ec53842_1252_1_4630 c (nat_lit 2)

private theorem ec53842_1252_1_6153 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c) ec53842_1252_1_378 (ec53842_1252_1_5683 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_803 (ec53842_1252_1_5683 c)

private theorem ec53842_1252_1_6159 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_755 (ec53842_1252_1_5683 c)

private theorem ec53842_1252_1_6162 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_789 (ec53842_1252_1_5683 c)

private theorem ec53842_1252_1_8214 :
    ∀ (c i : Nat), ec53842_1252_1_5131 c i → ec53842_1252_1_5131 c i :=
  fun (c : Nat) ↦ @ec53842_1252_1_429 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c)

private theorem ec53842_1252_1_9742 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5683 c) ec53842_1252_1_85 ec53842_1252_1_1697 :=
  fun (c : Nat) ↦ ec53842_1252_1_826 (ec53842_1252_1_5683 c) ec53842_1252_1_85 (ec53842_1252_1_4353 c) ec53842_1252_1_1697 (ec53842_1252_1_6153 c)

private theorem ec53842_1252_1_11628 :
    ∀ (c : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c) (ec53842_1252_1_794 (ec53842_1252_1_5683 c) ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4353 c) (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_6155 c)) (ec53842_1252_1_6159 c ec53842_1252_1_85 (ec53842_1252_1_4353 c) ec53842_1252_1_1697 (ec53842_1252_1_6153 c)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_6155 c) ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_6155 c) ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_6155 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_6155 c)) (ec53842_1252_1_6162 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9742 c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_6155 c) ec53842_1252_1_965 (ec53842_1252_1_4353 c) ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_6155 c) ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_6159 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9742 c))) (ec53842_1252_1_6162 c ec53842_1252_1_85 (ec53842_1252_1_4353 c) ec53842_1252_1_1697 (ec53842_1252_1_6153 c)) (ec53842_1252_1_4537 c ec53842_1252_1_576 (ec53842_1252_1_4493 c ec53842_1252_1_960 (ec53842_1252_1_3583 c) (ec53842_1252_1_4505 c))).1)))

private theorem ec53842_1252_1_11745 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.1

private theorem ec53842_1252_1_11799 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11745 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11824 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11799 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11940 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11824 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11978 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11886 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11886 s))) (ec53842_1252_1_11886 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11886 s)

private theorem ec53842_1252_1_12066 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11886 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11978 s).1

private theorem ec53842_1252_1_12229 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_12313 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11895 k)).2.1

private theorem ec53842_1252_1_12328 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12021 s)

private theorem ec53842_1252_1_12986 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_4688 c (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_4688 c (ec53842_1252_1_239 k)) (ec53842_1252_1_8214 c k (ec53842_1252_1_11940 ι ec_h0 C c S k genericMarker).2)

private theorem ec53842_1252_1_13259 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4353 c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4680 c (ec53842_1252_1_239 k) (ec53842_1252_1_12986 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14269 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12313 k (ec53842_1252_1_12229 k (ec53842_1252_1_4635 c (ec53842_1252_1_11895 k) (ec53842_1252_1_11628 c) (ec53842_1252_1_4703 c (ec53842_1252_1_11895 k) (ec53842_1252_1_13259 ι ec_h0 C c S k genericMarker))))

private theorem ec53842_1252_1_19702 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12021 s) → @LE.le Real Real.instLE (ec53842_1252_1_12021 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12328 s B

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_20004 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_14269 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_20043 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19702 s B).1 (ec53842_1252_1_12066 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20315 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12021 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12021 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19702 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20043 s B hB)

private theorem ec53842_1252_1_21392 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

private theorem ec53842_1252_1_21394 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

private theorem ec53842_1252_1_21396 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

private theorem ec53842_1252_1_21399 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1773580496000225252146077836982722630556514133200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1773580496000225252146077836982722630556514133200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1773580496000225252146077836982722630556514133200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) d t :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)

private theorem ec53842_1252_1_21403 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21408 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21409 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21410 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21412 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21414 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21415 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21420 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21390 c k s p B)

private theorem ec53842_1252_1_21423 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_576 ec53842_1252_1_7678 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_7678) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21409 c k s p B ec53842_1252_1_576 ec53842_1252_1_7678

private theorem ec53842_1252_1_21529 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7484 (ec53842_1252_1_21384 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7484 (ec53842_1252_1_11868 s) (ec53842_1252_1_21384 c k s p B) (ec53842_1252_1_21396 c k s p B)

private theorem ec53842_1252_1_21605 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7345 (ec53842_1252_1_21382 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7345 (ec53842_1252_1_11923 s) (ec53842_1252_1_21382 c k s p B) (ec53842_1252_1_21529 c k s p B)

private theorem ec53842_1252_1_21685 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7298 (ec53842_1252_1_21380 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7298 (ec53842_1252_1_11835 s) (ec53842_1252_1_21380 c k s p B) (ec53842_1252_1_21605 c k s p B)

private theorem ec53842_1252_1_21741 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7173 (ec53842_1252_1_21378 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7173 (ec53842_1252_1_12135 s) (ec53842_1252_1_21378 c k s p B) (ec53842_1252_1_21685 c k s p B)

private theorem ec53842_1252_1_21792 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_7045 (ec53842_1252_1_21376 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_7045 (ec53842_1252_1_12166 s) (ec53842_1252_1_21376 c k s p B) (ec53842_1252_1_21741 c k s p B)

private theorem ec53842_1252_1_21840 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6892 (ec53842_1252_1_21374 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6892 (ec53842_1252_1_12512 s) (ec53842_1252_1_21374 c k s p B) (ec53842_1252_1_21792 c k s p B)

private theorem ec53842_1252_1_21887 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6823 (ec53842_1252_1_21368 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6823 (ec53842_1252_1_20096 s p) (ec53842_1252_1_21368 c k s p B) (ec53842_1252_1_21840 c k s p B)

private theorem ec53842_1252_1_21928 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6736 (ec53842_1252_1_21367 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6736 (ec53842_1252_1_12288 s) (ec53842_1252_1_21367 c k s p B) (ec53842_1252_1_21887 c k s p B)

private theorem ec53842_1252_1_21956 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6630 (ec53842_1252_1_21365 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6630 (ec53842_1252_1_12272 s) (ec53842_1252_1_21365 c k s p B) (ec53842_1252_1_21928 c k s p B)

private theorem ec53842_1252_1_21976 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6434 (ec53842_1252_1_21363 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6434 (ec53842_1252_1_12342 s) (ec53842_1252_1_21363 c k s p B) (ec53842_1252_1_21956 c k s p B)

private theorem ec53842_1252_1_21993 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6347 (ec53842_1252_1_21359 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6347 (ec53842_1252_1_19811 s B) (ec53842_1252_1_21359 c k s p B) (ec53842_1252_1_21976 c k s p B)

private theorem ec53842_1252_1_22006 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6185 (ec53842_1252_1_21352 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6185 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21352 c k s p B) (ec53842_1252_1_21993 c k s p B)

private theorem ec53842_1252_1_22014 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_6051 (ec53842_1252_1_21350 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_6051 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21350 c k s p B) (ec53842_1252_1_22006 c k s p B)

private theorem ec53842_1252_1_22020 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5904 (ec53842_1252_1_21348 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5904 (ec53842_1252_1_12324 s) (ec53842_1252_1_21348 c k s p B) (ec53842_1252_1_22014 c k s p B)

private theorem ec53842_1252_1_22025 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5811 (ec53842_1252_1_21345 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5811 (ec53842_1252_1_20099 s p) (ec53842_1252_1_21345 c k s p B) (ec53842_1252_1_22020 c k s p B)

private theorem ec53842_1252_1_22028 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5688 (ec53842_1252_1_21313 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5688 (ec53842_1252_1_20271 c s p) (ec53842_1252_1_21313 c k s p B) (ec53842_1252_1_22025 c k s p B)

private theorem ec53842_1252_1_22058 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_19754 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_5544) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_5544 (ec53842_1252_1_19754 B) (ec53842_1252_1_21292 c k s p B) (ec53842_1252_1_22028 c k s p B)

private theorem ec53842_1252_1_22059 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5544 (ec53842_1252_1_21292 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5544 (ec53842_1252_1_19754 B) (ec53842_1252_1_21292 c k s p B) (ec53842_1252_1_22028 c k s p B)

private theorem ec53842_1252_1_22137 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5403 (ec53842_1252_1_21269 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5403 (ec53842_1252_1_19837 s B) (ec53842_1252_1_21269 c k s p B) (ec53842_1252_1_22059 c k s p B)

private theorem ec53842_1252_1_22138 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_19837 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_5403) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_5403 (ec53842_1252_1_19837 s B) (ec53842_1252_1_21269 c k s p B) (ec53842_1252_1_22059 c k s p B)

private theorem ec53842_1252_1_22199 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5242 (ec53842_1252_1_21240 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5242 (ec53842_1252_1_20182 c s p) (ec53842_1252_1_21240 c k s p B) (ec53842_1252_1_22137 c k s p B)

private theorem ec53842_1252_1_22268 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_5086 (ec53842_1252_1_21216 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_5086 (ec53842_1252_1_12215 s) (ec53842_1252_1_21216 c k s p B) (ec53842_1252_1_22199 c k s p B)

private theorem ec53842_1252_1_22325 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4970 (ec53842_1252_1_21140 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4970 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21140 c k s p B) (ec53842_1252_1_22268 c k s p B)

private theorem ec53842_1252_1_22371 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4755 (ec53842_1252_1_21009 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4755 (ec53842_1252_1_20259 c s p) (ec53842_1252_1_21009 c k s p B) (ec53842_1252_1_22325 c k s p B)

private theorem ec53842_1252_1_22408 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4533 (ec53842_1252_1_20980 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4533 (ec53842_1252_1_11914 s) (ec53842_1252_1_20980 c k s p B) (ec53842_1252_1_22371 c k s p B)

private theorem ec53842_1252_1_22484 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4482 (ec53842_1252_1_20867 k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4482 (ec53842_1252_1_20409 c s p B) (ec53842_1252_1_20867 k s p B) (ec53842_1252_1_22408 c k s p B)

private theorem ec53842_1252_1_22521 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4233 (ec53842_1252_1_20830 k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4233 (ec53842_1252_1_19734 s B) (ec53842_1252_1_20830 k s p B) (ec53842_1252_1_22484 c k s p B)

private theorem ec53842_1252_1_22565 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_4091 (ec53842_1252_1_20775 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_4091 (ec53842_1252_1_19900 s B) (ec53842_1252_1_20775 k s p) (ec53842_1252_1_22521 c k s p B)

private theorem ec53842_1252_1_22603 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_3872 (ec53842_1252_1_20741 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_3872 (ec53842_1252_1_11838 s) (ec53842_1252_1_20741 k s p) (ec53842_1252_1_22565 c k s p B)

private theorem ec53842_1252_1_22635 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_3748 (ec53842_1252_1_20702 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_3748 (ec53842_1252_1_11886 s) (ec53842_1252_1_20702 k s p) (ec53842_1252_1_22603 c k s p B)

private theorem ec53842_1252_1_22664 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_3437 (ec53842_1252_1_20679 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_3437 (ec53842_1252_1_12219 s) (ec53842_1252_1_20679 k s p) (ec53842_1252_1_22635 c k s p B)

private theorem ec53842_1252_1_22695 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12320 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_3194) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_3194 (ec53842_1252_1_12320 s) (ec53842_1252_1_20660 k s p) (ec53842_1252_1_22664 c k s p B)

private theorem ec53842_1252_1_22696 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_3194 (ec53842_1252_1_20660 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_3194 (ec53842_1252_1_12320 s) (ec53842_1252_1_20660 k s p) (ec53842_1252_1_22664 c k s p B)

private theorem ec53842_1252_1_22713 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_19754 B)) ec53842_1252_1_9165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12320 s) (ec53842_1252_1_19754 B))) (Nat.add ec53842_1252_1_8525 ec53842_1252_1_9165) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21408 c k s p B (ec53842_1252_1_12320 s) (ec53842_1252_1_19754 B) ec53842_1252_1_8525 ec53842_1252_1_9165 (ec53842_1252_1_22695 c k s p B)

private theorem ec53842_1252_1_22721 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2984 (ec53842_1252_1_20625 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2984 (ec53842_1252_1_12080 s) (ec53842_1252_1_20625 k s p) (ec53842_1252_1_22696 c k s p B)

private theorem ec53842_1252_1_22741 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2820 (ec53842_1252_1_20600 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2820 (ec53842_1252_1_11878 s) (ec53842_1252_1_20600 k s p) (ec53842_1252_1_22721 c k s p B)

private theorem ec53842_1252_1_22763 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2581 (ec53842_1252_1_20577 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2581 (ec53842_1252_1_12169 k) (ec53842_1252_1_20577 k s p) (ec53842_1252_1_22741 c k s p B)

private theorem ec53842_1252_1_22764 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12169 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7572 ec53842_1252_1_2581) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21392 c k s p B ec53842_1252_1_2581 (ec53842_1252_1_12169 k) (ec53842_1252_1_20577 k s p) (ec53842_1252_1_22741 c k s p B)

private theorem ec53842_1252_1_22781 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12169 k))) (Nat.mul (nat_lit 65536) ec53842_1252_1_8368) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21403 c k s p B (ec53842_1252_1_12169 k) ec53842_1252_1_8368 (nat_lit 65536) (ec53842_1252_1_22764 c k s p B)

private theorem ec53842_1252_1_22783 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2413 (ec53842_1252_1_20530 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2413 (ec53842_1252_1_11895 k) (ec53842_1252_1_20530 k s p) (ec53842_1252_1_22763 c k s p B)

private theorem ec53842_1252_1_22784 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 ec53842_1252_1_2413) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B ec53842_1252_1_2413 (ec53842_1252_1_11895 k) (ec53842_1252_1_20530 k s p) (ec53842_1252_1_22763 c k s p B)

private theorem ec53842_1252_1_22802 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_12147 k) ec53842_1252_1_10045 → @LT.lt Real Real.instLT (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8419 ec53842_1252_1_10045) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21410 c k s p B (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_8419 ec53842_1252_1_10045 (ec53842_1252_1_22781 c k s p B)

private theorem ec53842_1252_1_22804 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_965 ec53842_1252_1_7789 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_8295 ec53842_1252_1_7789) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21412 c k s p B (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_8295 ec53842_1252_1_7789 (ec53842_1252_1_22784 c k s p B)

private theorem ec53842_1252_1_22809 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_2336 (ec53842_1252_1_20489 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_2336 (ec53842_1252_1_12021 s) (ec53842_1252_1_20489 k s p) (ec53842_1252_1_22783 c k s p B)

private theorem ec53842_1252_1_22825 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_1985 (ec53842_1252_1_20340 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_1985 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20340 k s p) (ec53842_1252_1_22809 c k s p B)

private theorem ec53842_1252_1_22837 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_1722 (ec53842_1252_1_20206 k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_1722 (ec53842_1252_1_11872 s) (ec53842_1252_1_20206 k s p) (ec53842_1252_1_22825 c k s p B)

private theorem ec53842_1252_1_22857 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_1045 (ec53842_1252_1_19731 k s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_1045 (ec53842_1252_1_19973 s p) (ec53842_1252_1_19731 k s) (ec53842_1252_1_22837 c k s p B)

private theorem ec53842_1252_1_22872 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_638 (ec53842_1252_1_12111 k) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_638 (ec53842_1252_1_11907 s) (ec53842_1252_1_12111 k) (ec53842_1252_1_22857 c k s p B)

private theorem ec53842_1252_1_22878 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_506 ec53842_1252_1_4428 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_506 (ec53842_1252_1_239 k) ec53842_1252_1_4428 (ec53842_1252_1_22872 c k s p B)

private theorem ec53842_1252_1_22891 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B) ec53842_1252_1_115 ec53842_1252_1_1517 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21399 c k s p B ec53842_1252_1_115 ec53842_1252_1_2813 ec53842_1252_1_1517 (ec53842_1252_1_22878 c k s p B)

private theorem ec53842_1252_1_22908 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1773580496000225252146077836982722630556514133200) ec53842_1252_1_7572 (ec53842_1252_1_21389 c k s p B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7572 (nat_lit 1)) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21394 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1773580496000225252146077836982722630556514133200)) (ec53842_1252_1_22891 c k s p B)

private theorem ec53842_1252_1_22987 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_7678) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21423 c k s p B (nat_lit 1048576) (ec53842_1252_1_22908 c k s p B)

private theorem ec53842_1252_1_23151 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12320 s) (ec53842_1252_1_19754 B))) (Nat.add ec53842_1252_1_8525 ec53842_1252_1_9165) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22713 c k s p B (ec53842_1252_1_22058 c k s p B)

private theorem ec53842_1252_1_23155 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (ec53842_1252_1_19837 s B) ec53842_1252_1_9142 → @Eq Real (ec53842_1252_1_19837 s B) (ec53842_1252_1_19867 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10549 ec53842_1252_1_9142) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21415 c k s p B (ec53842_1252_1_19867 s B) (ec53842_1252_1_19837 s B) ec53842_1252_1_10549 ec53842_1252_1_9142 (ec53842_1252_1_23151 c k s p B)

private theorem ec53842_1252_1_23304 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_19837 s B) (ec53842_1252_1_19867 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10549 ec53842_1252_1_9142) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23155 c k s p B (ec53842_1252_1_22138 c k s p B)

private theorem ec53842_1252_1_23305 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10549 ec53842_1252_1_9142) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23304 c k s p B (ec53842_1252_1_20315 s B hB)

private theorem ec53842_1252_1_23312 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 240844799)) ec53842_1252_1_11099) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_11099 Bool.false (nat_lit 240844799) (ec53842_1252_1_23305 c k s p B hB)

private theorem ec53842_1252_1_23314 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21390 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_8295 ec53842_1252_1_7789) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22804 c k s p B (ec53842_1252_1_22987 c k s p B)

private theorem ec53842_1252_1_23403 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8419 ec53842_1252_1_10045) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22802 c k s p B (ec53842_1252_1_23314 c k s p B)

private theorem ec53842_1252_1_23404 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_8419 ec53842_1252_1_10045) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23403 c k s p B (ec53842_1252_1_20004 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_23406 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.mul (Nat.succ (nat_lit 366767850273392243507199)) ec53842_1252_1_10838) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21414 c k s p B ec53842_1252_1_10838 Bool.true (nat_lit 366767850273392243507199) (ec53842_1252_1_23404 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23408 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) ec53842_1252_1_11100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10845 ec53842_1252_1_11100) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21420 c k s p B ec53842_1252_1_10845 ec53842_1252_1_11100 Bool.true Bool.false (ec53842_1252_1_23406 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23508_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21390 c k s p B) (Nat.add ec53842_1252_1_10845 ec53842_1252_1_11100) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23408 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23312 c k s p B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23508_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23508_s841_oai
