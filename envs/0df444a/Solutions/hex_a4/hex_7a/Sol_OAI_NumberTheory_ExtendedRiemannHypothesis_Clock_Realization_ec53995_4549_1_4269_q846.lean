-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4269_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:56:44.035216+00:00
-- url     : https://prove2.me/submissions/b17cb580-56b1-4e94-8403-3ab8a3dfa953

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
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001
import Definitions.hex_3e.hex_63.Def_OAIQ846ER004

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Expr
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operator formulas

For the ERH high-digit upgrade, one must evaluate certain polarized slope-window
coefficients by *small computations*. These coefficients act on a vector indexed by a
finite type of angular cells. The elementary operations are integer linear combinations,
selection of component blocks, and application of a "letter" matrix.

This file defines formulas corresponding to computations, with a direct interpretation
as matrices over a ring (e.g. endomorphisms of an additive group). The data beyond the
matrix itself are important; in application the operations have to be performed over
algebraic integers, using fan splits that need not be linear. A formula is a tree, rather
than a DAG; the constructions will tolerate the cost of duplicating intermediate
computations, provided they are suitably balanced.

## Notation

* `Expr C L`: formulas for cells `C` and letter alphabet `L`.
* `Expr.eval T f`: matrix interpretation of `f` when the letters are matrices `T`.
* `Expr.mass`, `Expr.deg`, `Expr.leaves`: costs for widths and split counts.
* `Expr.Forces`: witness that every contributing path contains a block with a property.
* `Expr.Homogeneous`: witness of homogeneous weighted degree, with scaling lemma.

Comparison with paper ERH § "Evaluating windows on vectors":
here paths go from root **operation** to inputs when viewing an expression recursively,
but from input to output in the actual vector computation. More precisely, the paths
for tracking costs follow one branch at sums and **both** factors (right first) at
products. A leaf `block` applies just one matrix block (equivalently, restrict input
cell, apply letter, restrict output cell).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

namespace Expr

variable {C L : Type}

theorem mass_pos (f : Expr C L) : 0 < f.mass := by
  induction f with
  | diag z _ => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 z.natAbs)
  | block => exact Nat.zero_lt_one
  | add _ _ hf hg => exact Nat.add_pos_left hf _
  | mul _ _ hf hg => exact Nat.mul_pos hf hg

end Expr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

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

private theorem ec53995_4549_1_63 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53995_4549_1_77 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53995_4549_1_63 (nat_lit 0)

private theorem ec53995_4549_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec53995_4549_1_89) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec53995_4549_1_89 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4549_1_89

private theorem ec53995_4549_1_158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53995_4549_1_112 p)

private theorem ec53995_4549_1_167 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s ec53995_4549_1_103 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_177 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 36) ec53995_4549_1_103 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53995_4549_1_90 p)

private theorem ec53995_4549_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec53995_4549_1_103) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec53995_4549_1_103

private theorem ec53995_4549_1_218 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec53995_4549_1_225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec53995_4549_1_235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4549_1_110)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec53995_4549_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec53995_4549_1_110

private theorem ec53995_4549_1_250 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53995_4549_1_175), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s ec53995_4549_1_175 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53995_4549_1_175

private theorem ec53995_4549_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53995_4549_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53995_4549_1_175

private theorem ec53995_4549_1_277 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53995_4549_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53995_4549_1_175

private theorem ec53995_4549_1_308 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53995_4549_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53995_4549_1_175

private theorem ec53995_4549_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53995_4549_1_89) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53995_4549_1_89 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec53995_4549_1_437 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec53995_4549_1_442 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec53995_4549_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_110) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_110 ((by decide +kernel))).2

private theorem ec53995_4549_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_98 ((by decide +kernel))).2

private theorem ec53995_4549_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_107)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_107)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_112 p) → @LE.le Real Real.instLE (ec53995_4549_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_107) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_158 p ec53995_4549_1_107 ((by decide +kernel))).2

private theorem ec53995_4549_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53995_4549_1_112 p) ec53995_4549_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53995_4549_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_533 p).2.1

private theorem ec53995_4549_1_590 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4549_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53995_4549_1_214 Bool.false (nat_lit 1000000) (nat_lit 1) ec53995_4549_1_128

private theorem ec53995_4549_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53995_4549_1_594 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53995_4549_1_594 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1

private theorem ec53995_4549_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_632 p) → @LE.le Real Real.instLE (ec53995_4549_1_632 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_183 p (ec53995_4549_1_632 p)

private theorem ec53995_4549_1_754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_631 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LT.lt Real Real.instLT (ec53995_4549_1_631 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_631 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53995_4549_1_631 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_631 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_631 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_631 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53995_4549_1_631 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_90 p) → @LE.le Real Real.instLE (ec53995_4549_1_90 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53995_4549_1_631 p) → @LE.le Real Real.instLE (ec53995_4549_1_631 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_631 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_631 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_631 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_183 p (ec53995_4549_1_631 p)

private theorem ec53995_4549_1_781 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_71 ec53995_4549_1_669 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_788 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_798 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669

private theorem ec53995_4549_1_871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b : Real), (@LE.le Real Real.instLE (ec53995_4549_1_838 p) b → False) → (@LT.lt Real Real.instLT b (ec53995_4549_1_838 p) → False) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_958 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_838 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53995_4549_1_838 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53995_4549_1_838 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) y) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec53995_4549_1_77 (nat_lit 3) (ec53995_4549_1_838 p)

private theorem ec53995_4549_1_1111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), (@LE.le Real Real.instLE (ec53995_4549_1_838 p) (ec53995_4549_1_486 p C f) → False) → (@LT.lt Real Real.instLT (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p) → False) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_871 p (ec53995_4549_1_486 p C f)

private theorem ec53995_4549_1_1368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_182 (ec53995_4549_1_1251 p C f)

private theorem ec53995_4549_1_1371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_190 (ec53995_4549_1_1251 p C f)

private theorem ec53995_4549_1_1372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_167 (ec53995_4549_1_1251 p C f)

private theorem ec53995_4549_1_1561 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_51 ec53995_4549_1_377 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781

private theorem ec53995_4549_1_1718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_308 (ec53995_4549_1_1672 p C f)

private theorem ec53995_4549_1_1719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_277 (ec53995_4549_1_1672 p C f)

private theorem ec53995_4549_1_1720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_250 (ec53995_4549_1_1672 p C f)

private theorem ec53995_4549_1_1721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_263 (ec53995_4549_1_1672 p C f)

private theorem ec53995_4549_1_1973 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) ec53995_4549_1_41 (ec53995_4549_1_541 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_181 (ec53995_4549_1_1251 p C f) ec53995_4549_1_41 (ec53995_4549_1_838 p) (ec53995_4549_1_541 p C f) (ec53995_4549_1_1372 p C f)

private theorem ec53995_4549_1_2155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) ec53995_4549_1_93 (ec53995_4549_1_1314 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1721 p C f ec53995_4549_1_93 (ec53995_4549_1_841 p) (ec53995_4549_1_1314 p C f) (ec53995_4549_1_1720 p C f)

private theorem ec53995_4549_1_2270 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) ec53995_4549_1_15 (ec53995_4549_1_542 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1721 p C f ec53995_4549_1_15 (ec53995_4549_1_903 p) (ec53995_4549_1_542 p C f) (ec53995_4549_1_2155 p C f)

private theorem ec53995_4549_1_2278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110687804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110687804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110687804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_796 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)

private theorem ec53995_4549_1_2280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) k Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 110687804) ec53995_4549_1_796 k) Bool.true → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)

private theorem ec53995_4549_1_2283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110687804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110687804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110687804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)

private theorem ec53995_4549_1_2289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110687804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110687804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110687804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_796 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)

private theorem ec53995_4549_1_2293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)

private theorem ec53995_4549_1_2295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2297 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2298 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53995_4549_1_2285 p C f)

private theorem ec53995_4549_1_2326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) ec53995_4549_1_620 ec53995_4549_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53995_4549_1_620) (Nat.mul n ec53995_4549_1_922) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2299 p C f ec53995_4549_1_620 ec53995_4549_1_922

private theorem ec53995_4549_1_2354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_1632 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1632 l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_1632

private theorem ec53995_4549_1_2390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_2062 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_2062 l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_2062

private theorem ec53995_4549_1_2411 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53995_4549_1_71 ec53995_4549_1_669 (Nat.add ec53995_4549_1_428 ec53995_4549_1_587) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 (nat_lit 0) (ec53995_4549_1_129 ec53995_4549_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53995_4549_1_787) (ec53995_4549_1_788 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53995_4549_1_787 ec53995_4549_1_428 ec53995_4549_1_587 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53995_4549_1_787 ec53995_4549_1_311 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53995_4549_1_787 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53995_4549_1_787) (ec53995_4549_1_798 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4549_1_1561) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53995_4549_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53995_4549_1_146) ec53995_4549_1_214 ec53995_4549_1_300 ec53995_4549_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53995_4549_1_787 ec53995_4549_1_146 ec53995_4549_1_207 (nat_lit 1000000) (ec53995_4549_1_788 (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53995_4549_1_1561)) (ec53995_4549_1_798 ec53995_4549_1_51 ec53995_4549_1_214 ec53995_4549_1_377 ec53995_4549_1_781) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53995_4549_1_214 ec53995_4549_1_146 Bool.false (nat_lit 1000000) (nat_lit 0) ec53995_4549_1_128)))

private theorem ec53995_4549_1_2418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4549_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_100 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53995_4549_1_214 (ec53995_4549_1_100 p) (ec53995_4549_1_343 p) ec53995_4549_1_2411

private theorem ec53995_4549_1_2419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_100 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_214 (ec53995_4549_1_100 p) ec53995_4549_1_2411 (ec53995_4549_1_343 p)

private theorem ec53995_4549_1_2423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_100 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_112 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4549_1_100 p) (ec53995_4549_1_112 p) (ec53995_4549_1_225 p) (ec53995_4549_1_2419 p)

private theorem ec53995_4549_1_2424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_112 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_100 p) (ec53995_4549_1_112 p) (ec53995_4549_1_2419 p) (ec53995_4549_1_225 p)

private theorem ec53995_4549_1_2468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_635 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_637 p) (ec53995_4549_1_635 p) ((ec53995_4549_1_532 p).1 (ec53995_4549_1_2424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53995_4549_1_635 p) (ec53995_4549_1_637 p) (ec53995_4549_1_235 p))

private theorem ec53995_4549_1_2475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_90 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_635 p) (ec53995_4549_1_90 p) (ec53995_4549_1_2468 p) (ec53995_4549_1_707 p)

private theorem ec53995_4549_1_2539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_755 (ec53995_4549_1_2226 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_755 (ec53995_4549_1_169 p) (ec53995_4549_1_2226 p C f) (ec53995_4549_1_2293 p C f)

private theorem ec53995_4549_1_2540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) (ec53995_4549_1_169 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_796 ec53995_4549_1_755) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2289 p C f ec53995_4549_1_755 (ec53995_4549_1_169 p) (ec53995_4549_1_2226 p C f) (ec53995_4549_1_2293 p C f)

private theorem ec53995_4549_1_2580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_750 p).1 (ec53995_4549_1_2475 p) ((ec53995_4549_1_533 p).1 (ec53995_4549_1_2424 p))

private theorem ec53995_4549_1_2581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53995_4549_1_90 p) (ec53995_4549_1_632 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_90 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53995_4549_1_632 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec53995_4549_1_750 p).2.2.2.2.2.2.2.2.2.2.1 (ec53995_4549_1_2580 p)

private theorem ec53995_4549_1_2594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_727 (ec53995_4549_1_2210 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_727 (ec53995_4549_1_208 p) (ec53995_4549_1_2210 p C f) (ec53995_4549_1_2539 p C f)

private theorem ec53995_4549_1_2604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_706 (ec53995_4549_1_2181 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_706 ec53995_4549_1_338 (ec53995_4549_1_2181 p C f) (ec53995_4549_1_2594 p C f)

private theorem ec53995_4549_1_2615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_642 (ec53995_4549_1_2158 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_642 ec53995_4549_1_64 (ec53995_4549_1_2158 p C f) (ec53995_4549_1_2604 p C f)

private theorem ec53995_4549_1_2624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_614 (ec53995_4549_1_2147 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_614 ec53995_4549_1_67 (ec53995_4549_1_2147 p C f) (ec53995_4549_1_2615 p C f)

private theorem ec53995_4549_1_2633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_602 (ec53995_4549_1_2126 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_602 ec53995_4549_1_68 (ec53995_4549_1_2126 p C f) (ec53995_4549_1_2624 p C f)

private theorem ec53995_4549_1_2637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 543999)) ec53995_4549_1_1791) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1791 Bool.false (nat_lit 543999) (ec53995_4549_1_2300 p C f (ec53995_4549_1_208 p) (ec53995_4549_1_169 p) ec53995_4549_1_1324 ec53995_4549_1_1363 (ec53995_4549_1_2278 p C f ec53995_4549_1_727 (ec53995_4549_1_208 p) (ec53995_4549_1_2210 p C f) (ec53995_4549_1_2539 p C f)) (ec53995_4549_1_2540 p C f) (ec53995_4549_1_2423 p))

private theorem ec53995_4549_1_2640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_550 (ec53995_4549_1_2104 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_550 ec53995_4549_1_66 (ec53995_4549_1_2104 p C f) (ec53995_4549_1_2633 p C f)

private theorem ec53995_4549_1_2647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_527 (ec53995_4549_1_2044 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_527 (ec53995_4549_1_676 p) (ec53995_4549_1_2044 p C f) (ec53995_4549_1_2640 p C f)

private theorem ec53995_4549_1_2653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 543999)) ec53995_4549_1_1774) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1774 Bool.false (nat_lit 543999) (ec53995_4549_1_2300 p C f ec53995_4549_1_338 (ec53995_4549_1_208 p) ec53995_4549_1_1310 ec53995_4549_1_1323 (ec53995_4549_1_2278 p C f ec53995_4549_1_706 ec53995_4549_1_338 (ec53995_4549_1_2181 p C f) (ec53995_4549_1_2594 p C f)) (ec53995_4549_1_2289 p C f ec53995_4549_1_727 (ec53995_4549_1_208 p) (ec53995_4549_1_2210 p C f) (ec53995_4549_1_2539 p C f)) (ec53995_4549_1_2418 p))

private theorem ec53995_4549_1_2655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_467 (ec53995_4549_1_1929 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_467 (ec53995_4549_1_877 p) (ec53995_4549_1_1929 p C f) (ec53995_4549_1_2647 p C f)

private theorem ec53995_4549_1_2664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_363 (ec53995_4549_1_1828 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_363 (ec53995_4549_1_462 p C f) (ec53995_4549_1_1828 p) (ec53995_4549_1_2655 p C f)

private theorem ec53995_4549_1_2668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_283 (ec53995_4549_1_1640 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_283 (ec53995_4549_1_670 p) (ec53995_4549_1_1640 p) (ec53995_4549_1_2664 p C f)

private theorem ec53995_4549_1_2676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_620) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_796 ec53995_4549_1_204) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2278 p C f ec53995_4549_1_204 ec53995_4549_1_620 (ec53995_4549_1_1430 p) (ec53995_4549_1_2668 p C f)

private theorem ec53995_4549_1_2677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_204 (ec53995_4549_1_1430 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_204 ec53995_4549_1_620 (ec53995_4549_1_1430 p) (ec53995_4549_1_2668 p C f)

private theorem ec53995_4549_1_2678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) ec53995_4549_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_796 ec53995_4549_1_204) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2289 p C f ec53995_4549_1_204 ec53995_4549_1_620 (ec53995_4549_1_1430 p) (ec53995_4549_1_2668 p C f)

private theorem ec53995_4549_1_2699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53995_4549_1_620) (Nat.mul (nat_lit 100) ec53995_4549_1_922) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2326 p C f (nat_lit 100) (ec53995_4549_1_2678 p C f)

private theorem ec53995_4549_1_2700 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53995_4549_1_620)) (Nat.mul (nat_lit 594) ec53995_4549_1_928) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2301 p C f ec53995_4549_1_620 ec53995_4549_1_928 (nat_lit 594) (ec53995_4549_1_2676 p C f)

private theorem ec53995_4549_1_2701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53995_4549_1_620) (Nat.mul (nat_lit 3) ec53995_4549_1_922) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2326 p C f (nat_lit 3) (ec53995_4549_1_2678 p C f)

private theorem ec53995_4549_1_2702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_109 (ec53995_4549_1_1205 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_109 (ec53995_4549_1_157 p) (ec53995_4549_1_1205 p) (ec53995_4549_1_2677 p C f)

private theorem ec53995_4549_1_2703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_157 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_796 ec53995_4549_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2278 p C f ec53995_4549_1_109 (ec53995_4549_1_157 p) (ec53995_4549_1_1205 p) (ec53995_4549_1_2677 p C f)

private theorem ec53995_4549_1_2704 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) (ec53995_4549_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_796 ec53995_4549_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2289 p C f ec53995_4549_1_109 (ec53995_4549_1_157 p) (ec53995_4549_1_1205 p) (ec53995_4549_1_2677 p C f)

private theorem ec53995_4549_1_2705 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real ec53995_4549_1_338 ec53995_4549_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1158 ec53995_4549_1_1293) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2297 p C f ec53995_4549_1_66 ec53995_4549_1_338 ec53995_4549_1_1158 ec53995_4549_1_1293 (ec53995_4549_1_2278 p C f ec53995_4549_1_550 ec53995_4549_1_66 (ec53995_4549_1_2104 p C f) (ec53995_4549_1_2633 p C f)) (ec53995_4549_1_2289 p C f ec53995_4549_1_706 ec53995_4549_1_338 (ec53995_4549_1_2181 p C f) (ec53995_4549_1_2594 p C f))

private theorem ec53995_4549_1_2706 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1158 ec53995_4549_1_1293) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2705 p C f ec53995_4549_1_590

private theorem ec53995_4549_1_2709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) ec53995_4549_1_67 ec53995_4549_1_1217 → @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_928 ec53995_4549_1_1217) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2297 p C f ec53995_4549_1_620 ec53995_4549_1_67 ec53995_4549_1_928 ec53995_4549_1_1217 (ec53995_4549_1_2676 p C f)

private theorem ec53995_4549_1_2711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 3199)) ec53995_4549_1_1738) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1738 Bool.false (nat_lit 3199) (ec53995_4549_1_2297 p C f (ec53995_4549_1_317 p) (ec53995_4549_1_676 p) ec53995_4549_1_1379 ec53995_4549_1_1095 (ec53995_4549_1_2301 p C f (ec53995_4549_1_169 p) ec53995_4549_1_1353 (nat_lit 200) (ec53995_4549_1_2278 p C f ec53995_4549_1_755 (ec53995_4549_1_169 p) (ec53995_4549_1_2226 p C f) (ec53995_4549_1_2293 p C f))) (ec53995_4549_1_2289 p C f ec53995_4549_1_527 (ec53995_4549_1_676 p) (ec53995_4549_1_2044 p C f) (ec53995_4549_1_2640 p C f)) (ec53995_4549_1_545 p))

private theorem ec53995_4549_1_2727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) (ec53995_4549_1_876 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_796 ec53995_4549_1_34) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2289 p C f ec53995_4549_1_34 (ec53995_4549_1_876 p) ec53995_4549_1_410 (ec53995_4549_1_2702 p C f)

private theorem ec53995_4549_1_2728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_876 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_796 ec53995_4549_1_34) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2278 p C f ec53995_4549_1_34 (ec53995_4549_1_876 p) ec53995_4549_1_410 (ec53995_4549_1_2702 p C f)

private theorem ec53995_4549_1_2729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f) ec53995_4549_1_34 ec53995_4549_1_410 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2283 p C f ec53995_4549_1_34 (ec53995_4549_1_876 p) ec53995_4549_1_410 (ec53995_4549_1_2702 p C f)

private theorem ec53995_4549_1_2730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (ec53995_4549_1_670 p) ec53995_4549_1_988 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_670 p)) (Nat.add ec53995_4549_1_893 ec53995_4549_1_988) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2298 p C f (ec53995_4549_1_157 p) (ec53995_4549_1_670 p) ec53995_4549_1_893 ec53995_4549_1_988 (ec53995_4549_1_2704 p C f)

private theorem ec53995_4549_1_2731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53995_4549_1_676 p)) ec53995_4549_1_1107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_676 p))) (Nat.add ec53995_4549_1_889 ec53995_4549_1_1107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2303 p C f (ec53995_4549_1_157 p) (ec53995_4549_1_676 p) ec53995_4549_1_889 ec53995_4549_1_1107 (ec53995_4549_1_2703 p C f)

private theorem ec53995_4549_1_2732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) ec53995_4549_1_139 ec53995_4549_1_1312 → @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_980 ec53995_4549_1_1312) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2300 p C f ec53995_4549_1_647 ec53995_4549_1_139 ec53995_4549_1_980 ec53995_4549_1_1312 (ec53995_4549_1_2700 p C f)

private theorem ec53995_4549_1_2733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 543999)) ec53995_4549_1_1712) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1712 Bool.false (nat_lit 543999) (ec53995_4549_1_2706 p C f)

private theorem ec53995_4549_1_2735 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real ec53995_4549_1_68 ec53995_4549_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1298 ec53995_4549_1_1179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2297 p C f ec53995_4549_1_137 ec53995_4549_1_68 ec53995_4549_1_1298 ec53995_4549_1_1179 (ec53995_4549_1_2301 p C f ec53995_4549_1_64 ec53995_4549_1_1259 (nat_lit 6) (ec53995_4549_1_2278 p C f ec53995_4549_1_642 ec53995_4549_1_64 (ec53995_4549_1_2158 p C f) (ec53995_4549_1_2604 p C f))) (ec53995_4549_1_2289 p C f ec53995_4549_1_602 ec53995_4549_1_68 (ec53995_4549_1_2126 p C f) (ec53995_4549_1_2624 p C f))

private theorem ec53995_4549_1_2737 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1298 ec53995_4549_1_1179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2735 p C f ec53995_4549_1_218

private theorem ec53995_4549_1_2763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) ec53995_4549_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_796 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2289 p C f (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 110687804)) (ec53995_4549_1_2729 p C f)

private theorem ec53995_4549_1_2764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110687804) ec53995_4549_1_796 (ec53995_4549_1_2266 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_4549_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_796 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2278 p C f (nat_lit 1) ec53995_4549_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 110687804)) (ec53995_4549_1_2729 p C f)

private theorem ec53995_4549_1_2769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (ec53995_4549_1_211 p (ec53995_4549_1_670 p)) ec53995_4549_1_1528 → @Eq Real (ec53995_4549_1_876 p) (ec53995_4549_1_211 p (ec53995_4549_1_670 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_872 ec53995_4549_1_1528) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2296 p C f (ec53995_4549_1_876 p) (ec53995_4549_1_211 p (ec53995_4549_1_670 p)) ec53995_4549_1_872 ec53995_4549_1_1528 (ec53995_4549_1_2728 p C f)

private theorem ec53995_4549_1_2770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 543999)) ec53995_4549_1_1728) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1728 Bool.false (nat_lit 543999) (ec53995_4549_1_2737 p C f)

private theorem ec53995_4549_1_2783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_1942 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1736 ec53995_4549_1_1942) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_1736 ec53995_4549_1_1942 Bool.false Bool.false (ec53995_4549_1_2733 p C f)

private theorem ec53995_4549_1_2787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53995_4549_1_138 ec53995_4549_1_68)) (Nat.add ec53995_4549_1_1267 ec53995_4549_1_1174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2303 p C f ec53995_4549_1_138 ec53995_4549_1_68 ec53995_4549_1_1267 ec53995_4549_1_1174 (ec53995_4549_1_2301 p C f ec53995_4549_1_67 ec53995_4549_1_1222 (nat_lit 6) (ec53995_4549_1_2278 p C f ec53995_4549_1_614 ec53995_4549_1_67 (ec53995_4549_1_2147 p C f) (ec53995_4549_1_2615 p C f))) (ec53995_4549_1_2278 p C f ec53995_4549_1_602 ec53995_4549_1_68 (ec53995_4549_1_2126 p C f) (ec53995_4549_1_2624 p C f))

private theorem ec53995_4549_1_2789 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_670 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30) (ec53995_4549_1_169 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_975 ec53995_4549_1_1391) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2296 p C f (ec53995_4549_1_670 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 30) (ec53995_4549_1_169 p)) ec53995_4549_1_975 ec53995_4549_1_1391 (ec53995_4549_1_2278 p C f ec53995_4549_1_283 (ec53995_4549_1_670 p) (ec53995_4549_1_1640 p) (ec53995_4549_1_2664 p C f)) (ec53995_4549_1_2299 p C f (ec53995_4549_1_169 p) ec53995_4549_1_1363 (nat_lit 30) (ec53995_4549_1_2540 p C f))

private theorem ec53995_4549_1_2790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_975 ec53995_4549_1_1391) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2789 p C f (ec53995_4549_1_536 p).2.1

private theorem ec53995_4549_1_2791 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_4549_1_146)) (Nat.mul (nat_lit 69) ec53995_4549_1_819) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2301 p C f ec53995_4549_1_146 ec53995_4549_1_819 (nat_lit 69) (ec53995_4549_1_2764 p C f)

private theorem ec53995_4549_1_2818 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_1787 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1750 ec53995_4549_1_1787) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_1750 ec53995_4549_1_1787 Bool.false Bool.false (ec53995_4549_1_2770 p C f)

private theorem ec53995_4549_1_2820 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add (nat_lit 0) ec53995_4549_1_816) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2295 p C f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_146 (nat_lit 0) ec53995_4549_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_2285 p C f)) (ec53995_4549_1_2763 p C f)

private theorem ec53995_4549_1_2821 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add (nat_lit 0) ec53995_4549_1_816) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2820 p C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53995_4549_1_2822 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) ec53995_4549_1_66 ec53995_4549_1_1147 → @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1713 ec53995_4549_1_1147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2297 p C f ec53995_4549_1_346 ec53995_4549_1_66 ec53995_4549_1_1713 ec53995_4549_1_1147 (ec53995_4549_1_2787 p C f)

private theorem ec53995_4549_1_2823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 3199)) ec53995_4549_1_1704) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1704 Bool.false (nat_lit 3199) (ec53995_4549_1_2790 p C f)

private theorem ec53995_4549_1_2826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) ec53995_4549_1_654 ec53995_4549_1_963 → @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_874 ec53995_4549_1_963) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2295 p C f ec53995_4549_1_217 ec53995_4549_1_654 ec53995_4549_1_874 ec53995_4549_1_963 (ec53995_4549_1_2791 p C f)

private theorem ec53995_4549_1_2846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 7471250)) ec53995_4549_1_863) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_863 Bool.true (nat_lit 7471250) (ec53995_4549_1_2821 p C f)

private theorem ec53995_4549_1_2863 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_1763 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1723 ec53995_4549_1_1763) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_1723 ec53995_4549_1_1763 Bool.false Bool.false (ec53995_4549_1_2823 p C f)

private theorem ec53995_4549_1_2884 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_1534 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_912 ec53995_4549_1_1534) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_912 ec53995_4549_1_1534 Bool.true Bool.true (ec53995_4549_1_2846 p C f)

private theorem ec53995_4549_1_2955 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real ec53995_4549_1_67 ec53995_4549_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_928 ec53995_4549_1_1217) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2709 p C f (ec53995_4549_1_2289 p C f ec53995_4549_1_614 ec53995_4549_1_67 (ec53995_4549_1_2147 p C f) (ec53995_4549_1_2615 p C f))

private theorem ec53995_4549_1_2956 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_928 ec53995_4549_1_1217) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2955 p C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53995_4549_1_2960 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE ec53995_4549_1_647 ec53995_4549_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_980 ec53995_4549_1_1312) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2732 p C f (ec53995_4549_1_2299 p C f ec53995_4549_1_64 ec53995_4549_1_1264 (nat_lit 256) (ec53995_4549_1_2289 p C f ec53995_4549_1_642 ec53995_4549_1_64 (ec53995_4549_1_2158 p C f) (ec53995_4549_1_2604 p C f)))

private theorem ec53995_4549_1_2961 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_980 ec53995_4549_1_1312) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2960 p C f ec53995_4549_1_442

private theorem ec53995_4549_1_2966 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 3263999)) ec53995_4549_1_1614) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1614 Bool.false (nat_lit 3263999) (ec53995_4549_1_2956 p C f)

private theorem ec53995_4549_1_2977 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 12749)) ec53995_4549_1_1664) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1664 Bool.false (nat_lit 12749) (ec53995_4549_1_2961 p C f)

private theorem ec53995_4549_1_2991 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_1692 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1632 ec53995_4549_1_1692) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2354 p C f ec53995_4549_1_1692 Bool.false Bool.false (ec53995_4549_1_2966 p C f)

private theorem ec53995_4549_1_3039 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_676 p))) (Nat.add ec53995_4549_1_889 ec53995_4549_1_1107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2731 p C f (ec53995_4549_1_2278 p C f ec53995_4549_1_527 (ec53995_4549_1_676 p) (ec53995_4549_1_2044 p C f) (ec53995_4549_1_2640 p C f))

private theorem ec53995_4549_1_3060 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (ec53995_4549_1_877 p) ec53995_4549_1_1057 → @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1568 ec53995_4549_1_1057) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2297 p C f (ec53995_4549_1_803 p) (ec53995_4549_1_877 p) ec53995_4549_1_1568 ec53995_4549_1_1057 (ec53995_4549_1_3039 p C f)

private theorem ec53995_4549_1_3061 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real ec53995_4549_1_66 ec53995_4549_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1713 ec53995_4549_1_1147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2822 p C f (ec53995_4549_1_2289 p C f ec53995_4549_1_550 ec53995_4549_1_66 (ec53995_4549_1_2104 p C f) (ec53995_4549_1_2633 p C f))

private theorem ec53995_4549_1_3063 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1713 ec53995_4549_1_1147) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3061 p C f ec53995_4549_1_437

private theorem ec53995_4549_1_3077 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_462 p C f) ec53995_4549_1_641) (Nat.add ec53995_4549_1_1018 ec53995_4549_1_992) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2298 p C f (ec53995_4549_1_462 p C f) ec53995_4549_1_641 ec53995_4549_1_1018 ec53995_4549_1_992 (ec53995_4549_1_2289 p C f ec53995_4549_1_363 (ec53995_4549_1_462 p C f) (ec53995_4549_1_1828 p) (ec53995_4549_1_2655 p C f)) (ec53995_4549_1_2701 p C f)

private theorem ec53995_4549_1_3082 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 543999)) ec53995_4549_1_1930) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1930 Bool.false (nat_lit 543999) (ec53995_4549_1_3063 p C f)

private theorem ec53995_4549_1_3108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE (ec53995_4549_1_462 p C f) (ec53995_4549_1_876 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1010 ec53995_4549_1_849) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2300 p C f (ec53995_4549_1_462 p C f) (ec53995_4549_1_876 p) ec53995_4549_1_1010 ec53995_4549_1_849 (ec53995_4549_1_2278 p C f ec53995_4549_1_363 (ec53995_4549_1_462 p C f) (ec53995_4549_1_1828 p) (ec53995_4549_1_2655 p C f)) (ec53995_4549_1_2727 p C f)

private theorem ec53995_4549_1_3109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1750 ec53995_4549_1_1787) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2818 p C f (ec53995_4549_1_2653 p C f)

private theorem ec53995_4549_1_3110 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53995_4549_1_2285 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_157 p) (ec53995_4549_1_670 p)) (Nat.add ec53995_4549_1_893 ec53995_4549_1_988) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2730 p C f (ec53995_4549_1_2289 p C f ec53995_4549_1_283 (ec53995_4549_1_670 p) (ec53995_4549_1_1640 p) (ec53995_4549_1_2664 p C f))

private theorem ec53995_4549_1_3181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LT.lt Real Real.instLT ec53995_4549_1_217 ec53995_4549_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_874 ec53995_4549_1_963) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2826 p C f (ec53995_4549_1_2699 p C f)

private theorem ec53995_4549_1_3182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_874 ec53995_4549_1_963) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3181 p C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec53995_4549_1_3207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 108278)) ec53995_4549_1_1515) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1515 Bool.true (nat_lit 108278) (ec53995_4549_1_3182 p C f)

private theorem ec53995_4549_1_3210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1723 ec53995_4549_1_1763) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2863 p C f (ec53995_4549_1_2711 p C f)

private theorem ec53995_4549_1_3230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_2020 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_2062 ec53995_4549_1_2020) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2390 p C f ec53995_4549_1_2020 Bool.false Bool.false (ec53995_4549_1_3210 p C f)

private theorem ec53995_4549_1_3281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_877 p) (ec53995_4549_1_803 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1568 ec53995_4549_1_1057) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3060 p C f (ec53995_4549_1_2289 p C f ec53995_4549_1_467 (ec53995_4549_1_877 p) (ec53995_4549_1_1929 p C f) (ec53995_4549_1_2647 p C f))

private theorem ec53995_4549_1_3315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @LE.le Real Real.instLE (ec53995_4549_1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_462 p C f) ec53995_4549_1_641) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1053 ec53995_4549_1_1566) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2300 p C f (ec53995_4549_1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53995_4549_1_462 p C f) ec53995_4549_1_641) ec53995_4549_1_1053 ec53995_4549_1_1566 (ec53995_4549_1_2278 p C f ec53995_4549_1_467 (ec53995_4549_1_877 p) (ec53995_4549_1_1929 p C f) (ec53995_4549_1_2647 p C f)) (ec53995_4549_1_3077 p C f)

private theorem ec53995_4549_1_3334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1568 ec53995_4549_1_1057) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3281 p C f (ec53995_4549_1_2581 p)

private theorem ec53995_4549_1_3355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 3199)) ec53995_4549_1_1830) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1830 Bool.false (nat_lit 3199) (ec53995_4549_1_3334 p C f)

private theorem ec53995_4549_1_3374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_1843 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1842 ec53995_4549_1_1843) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_1842 ec53995_4549_1_1843 Bool.false Bool.false (ec53995_4549_1_3355 p C f)

private theorem ec53995_4549_1_3421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1736 ec53995_4549_1_1942) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2783 p C f (ec53995_4549_1_3082 p C f)

private theorem ec53995_4549_1_3430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @Eq Real (ec53995_4549_1_876 p) (ec53995_4549_1_211 p (ec53995_4549_1_670 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_872 ec53995_4549_1_1528) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2769 p C f (ec53995_4549_1_3110 p C f)

private theorem ec53995_4549_1_3466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_2077 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_2125 ec53995_4549_1_2077) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_2125 ec53995_4549_1_2077 Bool.false Bool.false (ec53995_4549_1_3421 p C f)

private theorem ec53995_4549_1_3477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1632 ec53995_4549_1_1692) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2991 p C f (ec53995_4549_1_2977 p C f)

private theorem ec53995_4549_1_3508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_872 ec53995_4549_1_1528) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3430 p C f ((ec53995_4549_1_754 p).2.2.2.2.2.2.2.2.2.2.1 ((ec53995_4549_1_754 p).1 (ec53995_4549_1_2475 p) ((ec53995_4549_1_536 p).1 (ec53995_4549_1_2424 p))))

private theorem ec53995_4549_1_3527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ (nat_lit 3199)) ec53995_4549_1_1768) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f ec53995_4549_1_1768 Bool.false (nat_lit 3199) (ec53995_4549_1_3508 p C f)

private theorem ec53995_4549_1_3588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_912 ec53995_4549_1_1534) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2884 p C f (ec53995_4549_1_3207 p C f)

private theorem ec53995_4549_1_3666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_1803 ec53995_4549_1_1785) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_1803 ec53995_4549_1_1785 Bool.false Bool.false (ec53995_4549_1_2637 p C f) (ec53995_4549_1_3527 p C f)

private theorem ec53995_4549_1_3677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_2122 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_2089 ec53995_4549_1_2122) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_2089 ec53995_4549_1_2122 Bool.false Bool.false (ec53995_4549_1_3666 p C f)

private theorem ec53995_4549_1_3800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_2125 ec53995_4549_1_2077) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3466 p C f (ec53995_4549_1_3109 p C f)

private theorem ec53995_4549_1_3829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) ec53995_4549_1_2312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_2308 ec53995_4549_1_2312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f ec53995_4549_1_2308 ec53995_4549_1_2312 Bool.false Bool.false (ec53995_4549_1_3800 p C f)

private theorem ec53995_4549_1_3873 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add ec53995_4549_1_2062 ec53995_4549_1_2020) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_3230 p C f (ec53995_4549_1_3477 p C f)

private theorem ec53995_4549_1_4250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1719 p C f

private theorem ec53995_4549_1_4252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1372 p C f

private theorem ec53995_4549_1_4254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2302 p C f

private theorem ec53995_4549_1_4255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) ec53995_4549_1_15 (ec53995_4549_1_542 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2270 p C f

private theorem ec53995_4549_1_4257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1720 p C f

private theorem ec53995_4549_1_4258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) ec53995_4549_1_41 (ec53995_4549_1_541 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1973 p C f

private theorem ec53995_4549_1_4259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1368 p C f

private theorem ec53995_4549_1_4263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) ec53995_4549_1_93 (ec53995_4549_1_1314 p C f) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2155 p C f

private theorem ec53995_4549_1_4264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53995_4549_1_2285 p C f) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_2304 p C f

private theorem ec53995_4549_1_4265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec53995_4549_1_103 (ec53995_4549_1_1251 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53995_4549_1_103 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1371 p C f

private theorem ec53995_4549_1_4266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53995_4549_1_175 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ ec53995_4549_1_1718 p C f

private theorem ec53995_4549_1_4267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → ec53995_4549_1_845 p (ec53995_4549_1_486 p C f) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) (h : ec53995_4549_1_845 p (ec53995_4549_1_486 p C f)) ↦ ec53995_4549_1_2280 p C f (Nat.add ec53995_4549_1_2367 ec53995_4549_1_2469) (ec53995_4549_1_4254 p C f ec53995_4549_1_2367 ec53995_4549_1_2469 Bool.true Bool.false (ec53995_4549_1_4254 p C f ec53995_4549_1_2032 ec53995_4549_1_2223 Bool.true Bool.false (ec53995_4549_1_4254 p C f ec53995_4549_1_1549 ec53995_4549_1_1786 Bool.false Bool.true (ec53995_4549_1_4264 p C f ec53995_4549_1_1529 Bool.false (nat_lit 3199) (ec53995_4549_1_3108 p C f (ec53995_4549_1_77 (nat_lit 0) (ec53995_4549_1_4251 p C f) (ec53995_4549_1_841 p) (ec53995_4549_1_177 (ec53995_4549_1_1251 p C f) ec53995_4549_1_800 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_4251 p C f) (nat_lit 0) ec53995_4549_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53995_4549_1_4260 p C f)) (ec53995_4549_1_4265 p C f (nat_lit 1) (ec53995_4549_1_4251 p C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec53995_4549_1_4258 p C f)) (nat_lit 7) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_4260 p C f) ec53995_4549_1_388 ec53995_4549_1_605 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53995_4549_1_4260 p C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53995_4549_1_838 p) (nat_lit 0) ec53995_4549_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53995_4549_1_4260 p C f)) (ec53995_4549_1_4259 p C f ec53995_4549_1_41 (ec53995_4549_1_838 p) (ec53995_4549_1_4256 p C f) (ec53995_4549_1_4252 p C f)) (ec53995_4549_1_2580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_4260 p C f) (ec53995_4549_1_838 p) (ec53995_4549_1_486 p C f) ec53995_4549_1_309 ec53995_4549_1_332 (ec53995_4549_1_4265 p C f ec53995_4549_1_41 (ec53995_4549_1_838 p) (ec53995_4549_1_4256 p C f) (ec53995_4549_1_4252 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53995_4549_1_4260 p C f) (ec53995_4549_1_4251 p C f) ec53995_4549_1_174 (nat_lit 8) (ec53995_4549_1_4259 p C f (nat_lit 1) (ec53995_4549_1_4251 p C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec53995_4549_1_4258 p C f))) h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec53995_4549_1_175 (ec53995_4549_1_1672 p C f) (Nat.add ec53995_4549_1_694 ec53995_4549_1_619) (ec53995_4549_1_4251 p C f) (ec53995_4549_1_841 p) ec53995_4549_1_297 ec53995_4549_1_487 (ec53995_4549_1_4266 p C f (nat_lit 1) (ec53995_4549_1_4251 p C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4549_1_4255 p C f)) (ec53995_4549_1_4250 p C f ec53995_4549_1_93 (ec53995_4549_1_841 p) (ec53995_4549_1_4261 p C f) (ec53995_4549_1_4257 p C f)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53995_4549_1_4262 p C f) ec53995_4549_1_694 ec53995_4549_1_619 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53995_4549_1_4262 p C f) (ec53995_4549_1_903 p) (ec53995_4549_1_841 p) ec53995_4549_1_413 ec53995_4549_1_475 (ec53995_4549_1_4250 p C f ec53995_4549_1_15 (ec53995_4549_1_903 p) (ec53995_4549_1_4249 p C f) (ec53995_4549_1_4263 p C f)) (ec53995_4549_1_4266 p C f ec53995_4549_1_93 (ec53995_4549_1_841 p) (ec53995_4549_1_4261 p C f) (ec53995_4549_1_4257 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53995_4549_1_841 p)).2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53995_4549_1_4262 p C f) (ec53995_4549_1_4251 p C f) (ec53995_4549_1_903 p) ec53995_4549_1_266 ec53995_4549_1_385 (ec53995_4549_1_4250 p C f (nat_lit 1) (ec53995_4549_1_4251 p C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53995_4549_1_4255 p C f)) (ec53995_4549_1_4266 p C f ec53995_4549_1_15 (ec53995_4549_1_903 p) (ec53995_4549_1_4249 p C f) (ec53995_4549_1_4263 p C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53995_4549_1_4253 p C f) (ec53995_4549_1_853 p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection.mass p C ec_h0 ec_h1 t f hf) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53995_4549_1_212 (ec53995_4549_1_4253 p C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53995_4549_1_212 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53995_4549_1_212 ec53995_4549_1_146 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53995_4549_1_113))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53995_4549_1_113 (ec53995_4549_1_132 p C f) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr.mass_pos C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) f)).1)))))))) (ec53995_4549_1_3588 p C f)) (ec53995_4549_1_3873 p C f)) (ec53995_4549_1_3829 p C f (ec53995_4549_1_3677 p C f (ec53995_4549_1_3374 p C f (ec53995_4549_1_4264 p C f ec53995_4549_1_1833 Bool.false (nat_lit 3199) (ec53995_4549_1_3315 p C f (ec53995_4549_1_958 p (ec53995_4549_1_4251 p C f) (ec53995_4549_1_2580 p) h))))))) ((by decide +kernel))

private theorem ec53995_4549_1_4269_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))), @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f → (@LT.lt Real Real.instLT (ec53995_4549_1_486 p C f) (ec53995_4549_1_838 p) → False) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Type) (ec_h0 : Fintype C) (ec_h1 : DecidableEq C) (t : C → Real) (f : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr C (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Letter (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (hf : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.IsCorrection p C ec_h0 ec_h1 t f) ↦ ec53995_4549_1_1111 p C f (ec53995_4549_1_4267 p C ec_h0 ec_h1 t f hf)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4269_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4269_q846_oai
