-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.low_width_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T17:12:02.209828+00:00
-- url     : https://prove2.me/submissions/f9dc6970-5fe6-4033-982f-4f8054ae88b8

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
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
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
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
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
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
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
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
import Mathlib.Topology.Order.WithTop
import Definitions.hex_ca.hex_60.Def_OAIQ846ER043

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width API

The second argument of `WidthLE` is the *log* width. As in the manuscript's
“Widths and representatives”, bounds concern all the embeddings. We allow
negative log width in this predicate alone; when using a nonnegative budget,
impose nonnegativity separately.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le

lemma one : WidthLE (1 : R) 0 := by
  intro σ; simp

end Semiring

end WidthLE

open NumberField

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Result
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals shared by the jobs

This is the bit decomposition, padding tensor extension and preparation of low
signals (including price and budget), as in the ERH manuscript. See also
`Statement`, `Expansion`, `Chunks` in this directory.

Our variant begins with the entries **already** localized; it is the seed
provider who has split at sector walls. Thus we arrange the wall here as a
pure overlap bound: regardless of momentum, at most two entries can have
small support in that direction.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical

namespace Bits.Build

/-! ### Angular budget -/

private theorem ec8799_2327_1_277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_122 (ec8799_2327_1_276 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_14) ec8799_2327_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_2327_1_14)) (Nat.mul n ec8799_2327_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_14 ec8799_2327_1_130

private theorem ec8799_2327_1_294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_12) ec8799_2327_1_184 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_2327_1_12)) (Nat.mul n ec8799_2327_1_184) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_12 ec8799_2327_1_184

private theorem ec8799_2327_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_121 (ec8799_2327_1_275 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p)

private theorem ec8799_2327_1_300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_120 (ec8799_2327_1_274 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p) (ec8799_2327_1_299 p)

private theorem ec8799_2327_1_301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p) (ec8799_2327_1_299 p)

private theorem ec8799_2327_1_303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_118 (ec8799_2327_1_273 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_118 ec8799_2327_1_17 (ec8799_2327_1_273 p) (ec8799_2327_1_300 p)

private theorem ec8799_2327_1_304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_115 (ec8799_2327_1_269 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_115 ec8799_2327_1_15 (ec8799_2327_1_269 p) (ec8799_2327_1_303 p)

private theorem ec8799_2327_1_305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_111 (ec8799_2327_1_266 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_111 (ec8799_2327_1_160 p) (ec8799_2327_1_266 p) (ec8799_2327_1_304 p)

private theorem ec8799_2327_1_306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_102 (ec8799_2327_1_263 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_102 (ec8799_2327_1_114 p) (ec8799_2327_1_263 p) (ec8799_2327_1_305 p)

private theorem ec8799_2327_1_310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_101 (ec8799_2327_1_262 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_101 (ec8799_2327_1_94 p) (ec8799_2327_1_262 p) (ec8799_2327_1_306 p)

private theorem ec8799_2327_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_99 (ec8799_2327_1_260 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_99 (ec8799_2327_1_39 p) (ec8799_2327_1_260 p) (ec8799_2327_1_310 p)

private theorem ec8799_2327_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_93 (ec8799_2327_1_255 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_93 ec8799_2327_1_65 (ec8799_2327_1_255 p) (ec8799_2327_1_314 p)

private theorem ec8799_2327_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_89 (ec8799_2327_1_253 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_89 (ec8799_2327_1_117 p) (ec8799_2327_1_253 p) (ec8799_2327_1_319 p)

private theorem ec8799_2327_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_87 (ec8799_2327_1_247 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_87 (ec8799_2327_1_13 p) (ec8799_2327_1_247 p) (ec8799_2327_1_322 p)

private theorem ec8799_2327_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_31 ec8799_2327_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_234 ec8799_2327_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_31 ec8799_2327_1_11) ec8799_2327_1_15 ec8799_2327_1_234 ec8799_2327_1_180 (ec8799_2327_1_290 p ec8799_2327_1_31 ec8799_2327_1_11 ec8799_2327_1_188 ec8799_2327_1_187 (ec8799_2327_1_294 p (nat_lit 6) (ec8799_2327_1_301 p)) (ec8799_2327_1_280 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p))) (ec8799_2327_1_278 p ec8799_2327_1_115 ec8799_2327_1_15 (ec8799_2327_1_269 p) (ec8799_2327_1_303 p))

private theorem ec8799_2327_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_234 ec8799_2327_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_329 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec8799_2327_1_332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_80 (ec8799_2327_1_239 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_80 (ec8799_2327_1_42 p) (ec8799_2327_1_239 p) (ec8799_2327_1_328 p)

private theorem ec8799_2327_1_336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_76 (ec8799_2327_1_235 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_76 (ec8799_2327_1_46 p) (ec8799_2327_1_235 p) (ec8799_2327_1_332 p)

private theorem ec8799_2327_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_74 (ec8799_2327_1_225 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_74 (ec8799_2327_1_96 p) (ec8799_2327_1_225 p) (ec8799_2327_1_336 p)

private theorem ec8799_2327_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_67 (ec8799_2327_1_201 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_67 (ec8799_2327_1_79 p) (ec8799_2327_1_201 p) (ec8799_2327_1_340 p)

private theorem ec8799_2327_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_63 ec8799_2327_1_162 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_63 (ec8799_2327_1_116 p) ec8799_2327_1_162 (ec8799_2327_1_349 p)

private theorem ec8799_2327_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_40 ec8799_2327_1_112 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112 (ec8799_2327_1_355 p)

private theorem ec8799_2327_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_40) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112 (ec8799_2327_1_355 p)

private theorem ec8799_2327_1_364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) ec8799_2327_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88 (ec8799_2327_1_360 p)

private theorem ec8799_2327_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88 (ec8799_2327_1_360 p)

private theorem ec8799_2327_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90)) (Nat.mul (nat_lit 594) ec8799_2327_1_135) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_90 ec8799_2327_1_135 (nat_lit 594) (ec8799_2327_1_361 p)

private theorem ec8799_2327_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14)) (Nat.mul (nat_lit 6) ec8799_2327_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_292 p (nat_lit 6) (ec8799_2327_1_366 p)

private theorem ec8799_2327_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) (Nat.mul (nat_lit 256) ec8799_2327_1_131) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_289 p ec8799_2327_1_14 ec8799_2327_1_131 (nat_lit 256) (ec8799_2327_1_364 p)

private theorem ec8799_2327_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) ec8799_2327_1_137 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_288 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) ec8799_2327_1_141 ec8799_2327_1_137 (ec8799_2327_1_368 p)

private theorem ec8799_2327_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) ec8799_2327_1_11 ec8799_2327_1_185 → @Eq Real ec8799_2327_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) ec8799_2327_1_11 ec8799_2327_1_134 ec8799_2327_1_185 (ec8799_2327_1_373 p)

private theorem ec8799_2327_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_382 p (ec8799_2327_1_278 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p))

private theorem ec8799_2327_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_390 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec8799_2327_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_376 p (ec8799_2327_1_375 p)

private theorem ec8799_2327_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_435 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

/-! ### Pad tensor -/

variable {K : Type} [Field K] [NumberField K]

/-! ### Width-cost estimates -/

variable {p : Params} {Q : DigitPrime K}

private theorem ec8799_5671_1_38 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec8799_5671_1_53 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c_pos K ec_h0 ec_h1 Q

private theorem ec8799_5671_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec8799_5671_1_37) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec8799_5671_1_37 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_5671_1_37

private theorem ec8799_5671_1_74 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec8799_5671_1_38 (nat_lit 1)

private theorem ec8799_5671_1_104 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec8799_5671_1_123 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec8799_5671_1_82) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec8799_5671_1_82

private theorem ec8799_5671_1_134 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec8799_5671_1_82) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec8799_5671_1_82 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec8799_5671_1_82

private theorem ec8799_5671_1_139 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec8799_5671_1_82) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec8799_5671_1_82

private theorem ec8799_5671_1_142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec8799_5671_1_82), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 s ec8799_5671_1_82 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec8799_5671_1_82

private theorem ec8799_5671_1_146 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec8799_5671_1_82) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec8799_5671_1_82

private theorem ec8799_5671_1_167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec8799_5671_1_37) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec8799_5671_1_37 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec8799_5671_1_196 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)

private theorem ec8799_5671_1_210 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec8799_5671_1_214 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec8799_5671_1_271 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_5671_1_35 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5671_1_35 p) ec8799_5671_1_57)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5671_1_35 p) ec8799_5671_1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_5671_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_35 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_5671_1_35 p) → @LE.le Real Real.instLE (ec8799_5671_1_35 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5671_1_35 p) ec8799_5671_1_57) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec8799_5671_1_35 p) ec8799_5671_1_57 ((by decide +kernel))).2

private theorem ec8799_5671_1_273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5671_1_35 p) ec8799_5671_1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_5671_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_35 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_5671_1_271 p).2.1

private theorem ec8799_5671_1_292 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec8799_5671_1_277 K ec_h0 ec_h1 Q))) (ec8799_5671_1_277 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec8799_5671_1_277 K ec_h0 ec_h1 Q)).2

private theorem ec8799_5671_1_302 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec8799_5671_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec8799_5671_1_107 Bool.false (nat_lit 1000000) (nat_lit 1) ec8799_5671_1_73

private theorem ec8799_5671_1_332 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)

private theorem ec8799_5671_1_345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b : Real), (@LE.le Real Real.instLE (ec8799_5671_1_322 p) b → False) → @LT.lt Real Real.instLT b (ec8799_5671_1_322 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_5671_1_322 p)

private theorem ec8799_5671_1_358 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) ec8799_5671_1_334) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1338572) ec8799_5671_1_334

private theorem ec8799_5671_1_360 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) ec8799_5671_1_334), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 s ec8799_5671_1_334 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1338572) ec8799_5671_1_334

private theorem ec8799_5671_1_363 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) ec8799_5671_1_334) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_334 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1338572) ec8799_5671_1_334

private theorem ec8799_5671_1_365 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) ec8799_5671_1_334) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_334 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1338572) ec8799_5671_1_334

private theorem ec8799_5671_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec8799_5671_1_322 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec8799_5671_1_322 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec8799_5671_1_322 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_38 (nat_lit 2) (ec8799_5671_1_322 p)

private theorem ec8799_5671_1_448 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_5671_1_55 p) (ec8799_5671_1_45 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec8799_5671_1_55 p) (ec8799_5671_1_45 K ec_h0 ec_h1 Q)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.r p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_53 K ec_h0 ec_h1 Q))

private theorem ec8799_5671_1_455 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354

private theorem ec8799_5671_1_469 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354 ec8799_5671_1_50 ec8799_5671_1_354 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354

private theorem ec8799_5671_1_475 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354

private theorem ec8799_5671_1_510 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5671_1_35 p) ec8799_5671_1_57) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ (ec8799_5671_1_271 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_35 p) (ec8799_5671_1_53 K ec_h0 ec_h1 Q) hq.2)

private theorem ec8799_5671_1_526 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) ec8799_5671_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) ec8799_5671_1_67) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) ec8799_5671_1_67

private theorem ec8799_5671_1_565 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec8799_5671_1_322 p) (ec8799_5671_1_281 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5671_1_322 p) (ec8799_5671_1_281 K ec_h0 ec_h1 p Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec8799_5671_1_322 p) (ec8799_5671_1_281 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_566 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459

private theorem ec8799_5671_1_567 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459

private theorem ec8799_5671_1_568 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459

private theorem ec8799_5671_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459 ec8799_5671_1_95 ec8799_5671_1_459 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459

private theorem ec8799_5671_1_574 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_570 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_570 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5671_1_570

private theorem ec8799_5671_1_577 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_570 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5671_1_570

private theorem ec8799_5671_1_581 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5671_1_570

private theorem ec8799_5671_1_604 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec8799_5671_1_591 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec8799_5671_1_591 K ec_h0 ec_h1 p Q)).2

private theorem ec8799_5671_1_605 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535

private theorem ec8799_5671_1_606 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535 ec8799_5671_1_49 ec8799_5671_1_535 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535

private theorem ec8799_5671_1_612 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535

private theorem ec8799_5671_1_613 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_611 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5671_1_611

private theorem ec8799_5671_1_622 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5671_1_611

private theorem ec8799_5671_1_626 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 ec8799_5671_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 ec8799_5671_1_546 d t :=
  ec8799_5671_1_139 ec8799_5671_1_546

private theorem ec8799_5671_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_542 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_542 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_82 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_146 (ec8799_5671_1_542 p)

private theorem ec8799_5671_1_629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_542 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_542 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_82 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_123 (ec8799_5671_1_542 p)

private theorem ec8799_5671_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_542 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_542 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_139 (ec8799_5671_1_542 p)

private theorem ec8799_5671_1_632 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 ec8799_5671_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 ec8799_5671_1_546) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_82 d) :=
  ec8799_5671_1_123 ec8799_5671_1_546

private theorem ec8799_5671_1_634 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 ec8799_5671_1_546 ec8799_5671_1_82 ec8799_5671_1_546 :=
  ec8799_5671_1_142 ec8799_5671_1_546

private theorem ec8799_5671_1_635 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 ec8799_5671_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 ec8799_5671_1_546) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_82 d) :=
  ec8799_5671_1_146 ec8799_5671_1_546

private theorem ec8799_5671_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_542 p) ec8799_5671_1_82 (ec8799_5671_1_542 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_142 (ec8799_5671_1_542 p)

private theorem ec8799_5671_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_627 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_627 p)

private theorem ec8799_5671_1_639 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5671_1_630

private theorem ec8799_5671_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_627 p)

private theorem ec8799_5671_1_643 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec8799_5671_1_633 K ec_h0 ec_h1 p Q))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec8799_5671_1_633 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec8799_5671_1_633 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_645 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_630 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5671_1_630

private theorem ec8799_5671_1_647 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec8799_5671_1_633 K ec_h0 ec_h1 p Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ (ec8799_5671_1_643 K ec_h0 ec_h1 p Q).1

private theorem ec8799_5671_1_648 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec8799_5671_1_633 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ (ec8799_5671_1_643 K ec_h0 ec_h1 p Q).2

private theorem ec8799_5671_1_652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_569 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_569 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_82 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_123 (ec8799_5671_1_569 p)

private theorem ec8799_5671_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_569 p) ec8799_5671_1_82 (ec8799_5671_1_569 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_142 (ec8799_5671_1_569 p)

private theorem ec8799_5671_1_656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_569 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_569 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_139 (ec8799_5671_1_569 p)

private theorem ec8799_5671_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_569 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_569 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_82 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_146 (ec8799_5671_1_569 p)

private theorem ec8799_5671_1_659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_654 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_654 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_654 p)

private theorem ec8799_5671_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_654 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_654 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_654 p)

private theorem ec8799_5671_1_671 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608 ec8799_5671_1_148 ec8799_5671_1_608 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608

private theorem ec8799_5671_1_672 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608

private theorem ec8799_5671_1_673 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608

private theorem ec8799_5671_1_675 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608

private theorem ec8799_5671_1_676 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5671_1_674

private theorem ec8799_5671_1_678 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_674 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_674 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5671_1_674

private theorem ec8799_5671_1_679 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_674 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_674 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_674 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5671_1_674

private theorem ec8799_5671_1_680 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_674 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5671_1_674

private theorem ec8799_5671_1_682 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_674 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_674 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_5671_1_674

private theorem ec8799_5671_1_683 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651

private theorem ec8799_5671_1_686 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649

private theorem ec8799_5671_1_687 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651

private theorem ec8799_5671_1_688 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649 ec8799_5671_1_89 ec8799_5671_1_649 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649

private theorem ec8799_5671_1_691 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649

private theorem ec8799_5671_1_693 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651

private theorem ec8799_5671_1_694 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651 ec8799_5671_1_77 ec8799_5671_1_651 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651

private theorem ec8799_5671_1_696 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649

private theorem ec8799_5671_1_697 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_690 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_690 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5671_1_690

private theorem ec8799_5671_1_698 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_690 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_690 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5671_1_690

private theorem ec8799_5671_1_699 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5671_1_684

private theorem ec8799_5671_1_700 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_690 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_690 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5671_1_690

private theorem ec8799_5671_1_701 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_684 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5671_1_684

private theorem ec8799_5671_1_711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p) ec8799_5671_1_87 (ec8799_5671_1_669 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p)

private theorem ec8799_5671_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p)

private theorem ec8799_5671_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_87 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p)

private theorem ec8799_5671_1_718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_87 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p)

private theorem ec8799_5671_1_721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_714 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_714 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_714 p)

private theorem ec8799_5671_1_722 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_714 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_714 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_714 p)

private theorem ec8799_5671_1_723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_714 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_714 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_714 p)

private theorem ec8799_5671_1_771 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_5671_1_72) ec8799_5671_1_205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5671_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_5671_1_72)) (Nat.mul n ec8799_5671_1_205) :=
  ec8799_5671_1_676 ec8799_5671_1_72 ec8799_5671_1_205

private theorem ec8799_5671_1_809 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354 ec8799_5671_1_5 ec8799_5671_1_203 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354 ec8799_5671_1_5 ec8799_5671_1_107 ec8799_5671_1_203 ec8799_5671_1_469

private theorem ec8799_5671_1_824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 350680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 350680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 350680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p)

private theorem ec8799_5671_1_825 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p) ec8799_5671_1_151 (ec8799_5671_1_810 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p)

private theorem ec8799_5671_1_826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 350680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 350680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 350680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_151 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p)

private theorem ec8799_5671_1_827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 350680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 350680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 350680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_151 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p)

private theorem ec8799_5671_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_828 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_828 p)

private theorem ec8799_5671_1_830 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_828 p)

private theorem ec8799_5671_1_831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_828 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_828 p)

private theorem ec8799_5671_1_833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_828 p)

private theorem ec8799_5671_1_835 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_828 p)

private theorem ec8799_5671_1_861 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459 ec8799_5671_1_51 ec8799_5671_1_306 :=
  ec8799_5671_1_566 ec8799_5671_1_51 ec8799_5671_1_31 ec8799_5671_1_306 ec8799_5671_1_572

private theorem ec8799_5671_1_884 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535 ec8799_5671_1_27 ec8799_5671_1_180 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535 ec8799_5671_1_27 ec8799_5671_1_314 ec8799_5671_1_180 ec8799_5671_1_606

private theorem ec8799_5671_1_886 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_542 p) ec8799_5671_1_43 (ec8799_5671_1_327 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_631 p ec8799_5671_1_43 (ec8799_5671_1_86 p) (ec8799_5671_1_327 p) (ec8799_5671_1_636 p)

private theorem ec8799_5671_1_887 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 ec8799_5671_1_546 ec8799_5671_1_43 ec8799_5671_1_383 :=
  ec8799_5671_1_626 ec8799_5671_1_43 ec8799_5671_1_32 ec8799_5671_1_383 ec8799_5671_1_634

private theorem ec8799_5671_1_888 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_569 p) ec8799_5671_1_43 ec8799_5671_1_383 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_656 p ec8799_5671_1_43 (ec8799_5671_1_98 p) ec8799_5671_1_383 (ec8799_5671_1_655 p)

private theorem ec8799_5671_1_897 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608 ec8799_5671_1_94 ec8799_5671_1_471 :=
  ec8799_5671_1_675 ec8799_5671_1_94 ec8799_5671_1_32 ec8799_5671_1_471 ec8799_5671_1_671

private theorem ec8799_5671_1_902 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649 ec8799_5671_1_36 ec8799_5671_1_303 :=
  ec8799_5671_1_696 ec8799_5671_1_36 ec8799_5671_1_314 ec8799_5671_1_303 ec8799_5671_1_688

private theorem ec8799_5671_1_903 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651 ec8799_5671_1_34 ec8799_5671_1_304 :=
  ec8799_5671_1_687 ec8799_5671_1_34 ec8799_5671_1_314 ec8799_5671_1_304 ec8799_5671_1_694

private theorem ec8799_5671_1_913 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459 ec8799_5671_1_0 ec8799_5671_1_175 :=
  ec8799_5671_1_566 ec8799_5671_1_0 ec8799_5671_1_30 ec8799_5671_1_175 ec8799_5671_1_861

private theorem ec8799_5671_1_920 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p) ec8799_5671_1_59 (ec8799_5671_1_337 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_712 p ec8799_5671_1_59 (ec8799_5671_1_348 p) (ec8799_5671_1_337 p) (ec8799_5671_1_711 p)

private theorem ec8799_5671_1_930 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_542 p) ec8799_5671_1_1 ec8799_5671_1_195 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_631 p ec8799_5671_1_1 (ec8799_5671_1_98 p) ec8799_5671_1_195 (ec8799_5671_1_886 p)

private theorem ec8799_5671_1_931 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 ec8799_5671_1_546 ec8799_5671_1_1 ec8799_5671_1_195 :=
  ec8799_5671_1_626 ec8799_5671_1_1 ec8799_5671_1_164 ec8799_5671_1_195 ec8799_5671_1_887

private theorem ec8799_5671_1_938 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec8799_5671_1_82 (ec8799_5671_1_569 p) ec8799_5671_1_1 ec8799_5671_1_195 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_656 p ec8799_5671_1_1 ec8799_5671_1_164 ec8799_5671_1_195 (ec8799_5671_1_888 p)

private theorem ec8799_5671_1_939 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_941 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_942 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_150 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_943 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_150 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_944 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_940 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_945 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_940 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_946 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_940 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_957 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651 ec8799_5671_1_19 ec8799_5671_1_204 :=
  ec8799_5671_1_687 ec8799_5671_1_19 ec8799_5671_1_31 ec8799_5671_1_204 ec8799_5671_1_903

private theorem ec8799_5671_1_958 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649 ec8799_5671_1_11 ec8799_5671_1_143 :=
  ec8799_5671_1_696 ec8799_5671_1_11 ec8799_5671_1_72 ec8799_5671_1_143 ec8799_5671_1_902

private theorem ec8799_5671_1_959 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608 ec8799_5671_1_46 ec8799_5671_1_308 :=
  ec8799_5671_1_675 ec8799_5671_1_46 ec8799_5671_1_30 ec8799_5671_1_308 ec8799_5671_1_897

private theorem ec8799_5671_1_973 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p) ec8799_5671_1_13 ec8799_5671_1_208 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_712 p ec8799_5671_1_13 (ec8799_5671_1_86 p) ec8799_5671_1_208 (ec8799_5671_1_920 p)

private theorem ec8799_5671_1_974 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_358 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_975 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_360 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_976 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_334 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_363 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_977 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_334 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_365 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_978 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1356236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1356236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1356236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_328 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_979 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1356236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1356236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1356236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_983 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_334 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_365 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_984 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1356236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1356236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1356236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_328 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_985 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_334 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_363 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_986 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_360 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_987 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_358 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_988 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_989 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_980 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_990 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_980 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_991 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_981 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_992 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_981 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_993 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5671_1_982 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_994 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_980 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_995 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5671_1_981 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_996 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_981 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_997 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_982 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_998 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_982 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_999 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_981 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1000 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_980 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1001 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_981 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1002 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_982 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1003 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_981 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1004 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_982 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1005 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_982 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1006 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_980 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1007 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5671_1_980 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1008 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_980 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1009 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_982 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1014 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p) ec8799_5671_1_78 ec8799_5671_1_662 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_824 p ec8799_5671_1_78 (ec8799_5671_1_348 p) ec8799_5671_1_662 (ec8799_5671_1_825 p)

private theorem ec8799_5671_1_1021 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608 ec8799_5671_1_21 ec8799_5671_1_177 :=
  ec8799_5671_1_675 ec8799_5671_1_21 ec8799_5671_1_29 ec8799_5671_1_177 ec8799_5671_1_959

private theorem ec8799_5671_1_1022 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) ec8799_5671_1_314 ec8799_5671_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_5671_1_314) (Nat.mul n ec8799_5671_1_518) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_994 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_518

private theorem ec8799_5671_1_1023 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) ec8799_5671_1_314 ec8799_5671_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_5671_1_314) (Nat.mul n ec8799_5671_1_518) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_996 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_518

private theorem ec8799_5671_1_1024 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) ec8799_5671_1_314 ec8799_5671_1_531 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_5671_1_314) (Nat.mul n ec8799_5671_1_531) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1002 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_531

private theorem ec8799_5671_1_1032 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_5671_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_148 (nat_lit 1)) :=
  ec8799_5671_1_672 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec8799_5671_1_1021

private theorem ec8799_5671_1_1037 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p) ec8799_5671_1_40 ec8799_5671_1_347 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_824 p ec8799_5671_1_40 ec8799_5671_1_314 ec8799_5671_1_347 (ec8799_5671_1_1014 p)

private theorem ec8799_5671_1_1040 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219902325558800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219902325558800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219902325558800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_311 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1041 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219902325558800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219902325558800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219902325558800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_311 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1043 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109951162781200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109951162781200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_318 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1044 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1045 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109951162781200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109951162781200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_318 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1046 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1047 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219902325558800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219902325558800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219902325558800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1048 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109951162781200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109951162781200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1050 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1051 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1052 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1053 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1054 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1055 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1056 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1057 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1058 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1059 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1060 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1061 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1062 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1063 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1064 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1065 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1066 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1069 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109951162781600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109951162781600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_340 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1070 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164926744170400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164926744170400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164926744170400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1072 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109951162781600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109951162781600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1073 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1074 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109951162781600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109951162781600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_340 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1075 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1076 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164926744170400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164926744170400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164926744170400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_339 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1077 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164926744170400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164926744170400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164926744170400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_339 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1079 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1080 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1081 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1082 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1083 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1084 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1085 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1086 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1087 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1088 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1089 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1090 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1091 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1092 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1093 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1094 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1095 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1096 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1097 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p) ec8799_5671_1_3 ec8799_5671_1_170 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_824 p ec8799_5671_1_3 ec8799_5671_1_115 ec8799_5671_1_170 (ec8799_5671_1_1037 p)

private theorem ec8799_5671_1_1106 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_150 ec8799_5671_1_81) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_943 K ec_h0 ec_h1 p Q ec8799_5671_1_81 (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_885 K ec_h0 ec_h1 p Q) (ec8799_5671_1_939 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1107 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) ec8799_5671_1_81 (ec8799_5671_1_885 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_941 K ec_h0 ec_h1 p Q ec8799_5671_1_81 (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_885 K ec_h0 ec_h1 p Q) (ec8799_5671_1_939 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p)) ec8799_5671_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_151 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_826 p (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 350680)) (ec8799_5671_1_1105 p)

private theorem ec8799_5671_1_1109 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_313 (ec8799_5671_1_951 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_313 ec8799_5671_1_32 (ec8799_5671_1_951 K ec_h0 ec_h1 p Q) (ec8799_5671_1_986 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1110 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_313 (ec8799_5671_1_949 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_313 ec8799_5671_1_32 (ec8799_5671_1_949 K ec_h0 ec_h1 p Q) (ec8799_5671_1_975 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1111 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_312 (ec8799_5671_1_950 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_312 ec8799_5671_1_32 (ec8799_5671_1_950 K ec_h0 ec_h1 p Q) (ec8799_5671_1_988 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1112 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_107 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec8799_5671_1_50 ec8799_5671_1_354 (Nat.add ec8799_5671_1_211 ec8799_5671_1_296) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_107 (nat_lit 0) (ec8799_5671_1_62 ec8799_5671_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec8799_5671_1_454) (ec8799_5671_1_475 ec8799_5671_1_5 ec8799_5671_1_107 ec8799_5671_1_203 ec8799_5671_1_469) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5671_1_454 ec8799_5671_1_211 ec8799_5671_1_296 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5671_1_454 ec8799_5671_1_135 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_5671_1_454 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_72 (nat_lit 0) ec8799_5671_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec8799_5671_1_454) (ec8799_5671_1_455 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_5671_1_809) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_5671_1_454 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec8799_5671_1_72) ec8799_5671_1_107 ec8799_5671_1_154 ec8799_5671_1_158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5671_1_454 ec8799_5671_1_72 ec8799_5671_1_97 (nat_lit 1000000) (ec8799_5671_1_475 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_5671_1_809)) (ec8799_5671_1_455 ec8799_5671_1_5 ec8799_5671_1_107 ec8799_5671_1_203 ec8799_5671_1_469) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_5671_1_107 ec8799_5671_1_72 Bool.false (nat_lit 1000000) (nat_lit 0) ec8799_5671_1_73)))

private theorem ec8799_5671_1_1113 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec8799_5671_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_47 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec8799_5671_1_107 (ec8799_5671_1_47 p) (ec8799_5671_1_167 p) ec8799_5671_1_1112

private theorem ec8799_5671_1_1114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_47 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_35 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec8799_5671_1_47 p) (ec8799_5671_1_35 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_107 (ec8799_5671_1_47 p) ec8799_5671_1_1112 (ec8799_5671_1_167 p))

private theorem ec8799_5671_1_1115 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) ec8799_5671_1_42 (ec8799_5671_1_760 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_941 K ec_h0 ec_h1 p Q ec8799_5671_1_42 (ec8799_5671_1_646 K ec_h0 ec_h1 p Q) (ec8799_5671_1_760 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1107 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1116 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) ec8799_5671_1_12 (ec8799_5671_1_650 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_941 K ec_h0 ec_h1 p Q ec8799_5671_1_12 (ec8799_5671_1_291 K ec_h0 ec_h1 Q) (ec8799_5671_1_650 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1115 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1117 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_300 (ec8799_5671_1_1028 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1048 K ec_h0 ec_h1 p Q ec8799_5671_1_300 (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1028 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1046 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1118 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_299 (ec8799_5671_1_1027 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1047 K ec_h0 ec_h1 p Q ec8799_5671_1_299 (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1027 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1044 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1119 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_295 (ec8799_5671_1_918 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_295 (ec8799_5671_1_348 p) (ec8799_5671_1_918 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1111 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1120 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_297 (ec8799_5671_1_915 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_297 (ec8799_5671_1_348 p) (ec8799_5671_1_915 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1109 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1121 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_297 (ec8799_5671_1_917 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_297 (ec8799_5671_1_348 p) (ec8799_5671_1_917 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1110 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1122 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_317 (ec8799_5671_1_1033 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_317 (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_1033 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1073 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1123 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_319 (ec8799_5671_1_1034 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_319 (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_1034 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1075 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1124 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_5671_1_291 K ec_h0 ec_h1 Q))) (Nat.mul (nat_lit 2) ec8799_5671_1_232) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_945 K ec_h0 ec_h1 p Q (ec8799_5671_1_291 K ec_h0 ec_h1 Q) ec8799_5671_1_232 (nat_lit 2) (ec8799_5671_1_942 K ec_h0 ec_h1 p Q ec8799_5671_1_12 (ec8799_5671_1_291 K ec_h0 ec_h1 Q) (ec8799_5671_1_650 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1115 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1125 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_289 (ec8799_5671_1_892 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_289 (ec8799_5671_1_86 p) (ec8799_5671_1_892 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1121 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1126 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_334 ec8799_5671_1_289) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_289 (ec8799_5671_1_86 p) (ec8799_5671_1_890 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1120 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1127 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_289 (ec8799_5671_1_890 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_289 (ec8799_5671_1_86 p) (ec8799_5671_1_890 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1120 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1128 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_328 ec8799_5671_1_285) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_978 K ec_h0 ec_h1 p Q ec8799_5671_1_285 (ec8799_5671_1_86 p) (ec8799_5671_1_891 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1119 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1129 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_334 ec8799_5671_1_289) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_289 (ec8799_5671_1_86 p) (ec8799_5671_1_892 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1121 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1130 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_285 (ec8799_5671_1_891 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_285 (ec8799_5671_1_86 p) (ec8799_5671_1_891 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1119 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1131 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_276 (ec8799_5671_1_1015 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1047 K ec_h0 ec_h1 p Q ec8799_5671_1_276 (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1015 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1118 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1132 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_279 (ec8799_5671_1_1016 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1048 K ec_h0 ec_h1 p Q ec8799_5671_1_279 (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1016 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1117 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1133 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_270 (ec8799_5671_1_879 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_270 (ec8799_5671_1_98 p) (ec8799_5671_1_879 K ec_h0 ec_h1 Q) (ec8799_5671_1_1127 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1134 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_259 (ec8799_5671_1_881 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_259 (ec8799_5671_1_98 p) (ec8799_5671_1_881 K ec_h0 ec_h1 Q) (ec8799_5671_1_1130 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1135 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_270 (ec8799_5671_1_880 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_270 (ec8799_5671_1_98 p) (ec8799_5671_1_880 K ec_h0 ec_h1 Q) (ec8799_5671_1_1125 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1136 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_298 (ec8799_5671_1_1029 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_298 (ec8799_5671_1_307 K ec_h0 ec_h1 Q) (ec8799_5671_1_1029 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1122 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1137 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_293 (ec8799_5671_1_1030 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_293 (ec8799_5671_1_307 K ec_h0 ec_h1 Q) (ec8799_5671_1_1030 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1123 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1138 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_224 (ec8799_5671_1_842 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_224 ec8799_5671_1_31 (ec8799_5671_1_842 K ec_h0 ec_h1 Q) (ec8799_5671_1_1133 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1139 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_5671_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_328 ec8799_5671_1_239) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_984 K ec_h0 ec_h1 p Q ec8799_5671_1_239 ec8799_5671_1_314 (ec8799_5671_1_811 K ec_h0 ec_h1 Q) (ec8799_5671_1_1134 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1140 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_239 (ec8799_5671_1_811 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_239 ec8799_5671_1_314 (ec8799_5671_1_811 K ec_h0 ec_h1 Q) (ec8799_5671_1_1134 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1141 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)) ec8799_5671_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_328 ec8799_5671_1_239) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_978 K ec_h0 ec_h1 p Q ec8799_5671_1_239 ec8799_5671_1_314 (ec8799_5671_1_811 K ec_h0 ec_h1 Q) (ec8799_5671_1_1134 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1142 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_224 (ec8799_5671_1_844 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_224 ec8799_5671_1_31 (ec8799_5671_1_844 K ec_h0 ec_h1 Q) (ec8799_5671_1_1135 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1143 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_269 (ec8799_5671_1_962 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1047 K ec_h0 ec_h1 p Q ec8799_5671_1_269 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_962 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1131 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1144 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_253 (ec8799_5671_1_964 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1048 K ec_h0 ec_h1 p Q ec8799_5671_1_253 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_964 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1132 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1145 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_186 (ec8799_5671_1_710 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_186 ec8799_5671_1_164 (ec8799_5671_1_710 K ec_h0 ec_h1 Q) (ec8799_5671_1_1140 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1146 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_5671_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_334 ec8799_5671_1_191) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_983 K ec_h0 ec_h1 p Q ec8799_5671_1_191 ec8799_5671_1_314 (ec8799_5671_1_742 K ec_h0 ec_h1 Q) (ec8799_5671_1_1142 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1147 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_5671_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_334 ec8799_5671_1_191) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_191 ec8799_5671_1_314 (ec8799_5671_1_739 K ec_h0 ec_h1 Q) (ec8799_5671_1_1138 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1148 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)) ec8799_5671_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_334 ec8799_5671_1_191) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_191 ec8799_5671_1_314 (ec8799_5671_1_742 K ec_h0 ec_h1 Q) (ec8799_5671_1_1142 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1149 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)) ec8799_5671_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_334 ec8799_5671_1_191) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_191 ec8799_5671_1_314 (ec8799_5671_1_739 K ec_h0 ec_h1 Q) (ec8799_5671_1_1138 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1150 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_191 (ec8799_5671_1_742 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_191 ec8799_5671_1_314 (ec8799_5671_1_742 K ec_h0 ec_h1 Q) (ec8799_5671_1_1142 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1151 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_191 (ec8799_5671_1_739 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_191 ec8799_5671_1_314 (ec8799_5671_1_739 K ec_h0 ec_h1 Q) (ec8799_5671_1_1138 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1152 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_286 (ec8799_5671_1_967 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_286 (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_967 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1136 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1153 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_282 (ec8799_5671_1_968 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_282 (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_968 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1137 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1154 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_126 (ec8799_5671_1_642 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_126 ec8799_5671_1_31 (ec8799_5671_1_642 K ec_h0 ec_h1 Q) (ec8799_5671_1_1145 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1155 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_144 (ec8799_5671_1_644 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_144 ec8799_5671_1_164 (ec8799_5671_1_644 K ec_h0 ec_h1 Q) (ec8799_5671_1_1151 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1156 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_144 (ec8799_5671_1_640 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_144 ec8799_5671_1_164 (ec8799_5671_1_640 K ec_h0 ec_h1 Q) (ec8799_5671_1_1150 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1157 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_221 (ec8799_5671_1_937 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1048 K ec_h0 ec_h1 p Q ec8799_5671_1_221 (ec8799_5671_1_322 p) (ec8799_5671_1_937 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1144 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1158 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_234 (ec8799_5671_1_936 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1047 K ec_h0 ec_h1 p Q ec8799_5671_1_234 (ec8799_5671_1_322 p) (ec8799_5671_1_936 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1143 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1159 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_318 ec8799_5671_1_221) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1045 K ec_h0 ec_h1 p Q ec8799_5671_1_221 (ec8799_5671_1_322 p) (ec8799_5671_1_937 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1144 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1160 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_79 ec8799_5671_1_465 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_79 (ec8799_5671_1_83 K ec_h0 ec_h1 Q) ec8799_5671_1_465 (ec8799_5671_1_1154 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1161 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_76 (ec8799_5671_1_507 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_76 ec8799_5671_1_30 (ec8799_5671_1_507 K ec_h0 ec_h1 Q) (ec8799_5671_1_1155 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1162 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_76 ec8799_5671_1_461 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_76 (ec8799_5671_1_83 K ec_h0 ec_h1 Q) ec8799_5671_1_461 (ec8799_5671_1_1156 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1163 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_249 (ec8799_5671_1_952 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_249 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_952 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1152 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1164 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_263 (ec8799_5671_1_953 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_263 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_953 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1153 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1165 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_54 ec8799_5671_1_310 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_54 ec8799_5671_1_30 ec8799_5671_1_310 (ec8799_5671_1_1160 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1166 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_44 ec8799_5671_1_309 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_44 ec8799_5671_1_30 ec8799_5671_1_309 (ec8799_5671_1_1162 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1167 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_44 (ec8799_5671_1_315 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_44 ec8799_5671_1_72 (ec8799_5671_1_315 K ec_h0 ec_h1 Q) (ec8799_5671_1_1161 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1168 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_207 (ec8799_5671_1_925 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1047 K ec_h0 ec_h1 p Q ec8799_5671_1_207 (ec8799_5671_1_48 K ec_h0 ec_h1 Q) (ec8799_5671_1_925 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1158 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1169 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_192 (ec8799_5671_1_926 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1048 K ec_h0 ec_h1 p Q ec8799_5671_1_192 (ec8799_5671_1_48 K ec_h0 ec_h1 Q) (ec8799_5671_1_926 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1157 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1170 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_7 ec8799_5671_1_133 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_979 K ec_h0 ec_h1 p Q ec8799_5671_1_7 ec8799_5671_1_72 ec8799_5671_1_133 (ec8799_5671_1_1165 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1171 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_6 ec8799_5671_1_156 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_987 K ec_h0 ec_h1 p Q ec8799_5671_1_6 ec8799_5671_1_72 ec8799_5671_1_156 (ec8799_5671_1_1166 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1172 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) ec8799_5671_1_6 (ec8799_5671_1_212 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_974 K ec_h0 ec_h1 p Q ec8799_5671_1_6 ec8799_5671_1_29 (ec8799_5671_1_212 K ec_h0 ec_h1 Q) (ec8799_5671_1_1167 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1173 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_236 (ec8799_5671_1_923 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_236 (ec8799_5671_1_322 p) (ec8799_5671_1_923 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1163 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1174 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_244 (ec8799_5671_1_922 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_244 (ec8799_5671_1_322 p) (ec8799_5671_1_922 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1164 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1175 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_340 ec8799_5671_1_236) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_236 (ec8799_5671_1_322 p) (ec8799_5671_1_923 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1163 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1176 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_339 ec8799_5671_1_244) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_244 (ec8799_5671_1_322 p) (ec8799_5671_1_922 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1164 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1177 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_129 (ec8799_5671_1_898 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1047 K ec_h0 ec_h1 p Q ec8799_5671_1_129 ec8799_5671_1_314 (ec8799_5671_1_898 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1168 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1178 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_153 (ec8799_5671_1_899 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1048 K ec_h0 ec_h1 p Q ec8799_5671_1_153 ec8799_5671_1_314 (ec8799_5671_1_899 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1169 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1179 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_171 (ec8799_5671_1_910 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_171 (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_910 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1174 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1180 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_174 (ec8799_5671_1_909 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_174 (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_909 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1173 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1181 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_96 (ec8799_5671_1_841 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1047 K ec_h0 ec_h1 p Q ec8799_5671_1_96 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_841 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1177 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1182 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_99 (ec8799_5671_1_840 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1048 K ec_h0 ec_h1 p Q ec8799_5671_1_99 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_840 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1178 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1183 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_141 (ec8799_5671_1_894 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_141 (ec8799_5671_1_48 K ec_h0 ec_h1 Q) (ec8799_5671_1_894 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1179 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1184 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_122 (ec8799_5671_1_895 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_122 (ec8799_5671_1_48 K ec_h0 ec_h1 Q) (ec8799_5671_1_895 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1180 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1185 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_39 (ec8799_5671_1_727 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1047 K ec_h0 ec_h1 p Q ec8799_5671_1_39 (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_727 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1181 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1186 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_58 (ec8799_5671_1_730 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1048 K ec_h0 ec_h1 p Q ec8799_5671_1_58 (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_730 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1182 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1187 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_85 (ec8799_5671_1_876 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_85 ec8799_5671_1_314 (ec8799_5671_1_876 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1184 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1188 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_100 (ec8799_5671_1_874 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_100 ec8799_5671_1_314 (ec8799_5671_1_874 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1183 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1189 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q)) ec8799_5671_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_311 ec8799_5671_1_2) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1041 K ec_h0 ec_h1 p Q ec8799_5671_1_2 ec8799_5671_1_72 (ec8799_5671_1_670 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1185 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1190 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) ec8799_5671_1_2 (ec8799_5671_1_670 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1047 K ec_h0 ec_h1 p Q ec8799_5671_1_2 ec8799_5671_1_72 (ec8799_5671_1_670 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1185 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1191 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q)) ec8799_5671_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_318 ec8799_5671_1_23) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1045 K ec_h0 ec_h1 p Q ec8799_5671_1_23 ec8799_5671_1_72 (ec8799_5671_1_668 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1186 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1192 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) ec8799_5671_1_23 (ec8799_5671_1_668 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1048 K ec_h0 ec_h1 p Q ec8799_5671_1_23 ec8799_5671_1_72 (ec8799_5671_1_668 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1186 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1193 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_33 (ec8799_5671_1_724 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_33 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_724 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1188 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1194 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_56 (ec8799_5671_1_726 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_56 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_726 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1187 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1195 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) ec8799_5671_1_15 ec8799_5671_1_182 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1072 K ec_h0 ec_h1 p Q ec8799_5671_1_15 (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_182 (ec8799_5671_1_1194 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1196 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) ec8799_5671_1_24 ec8799_5671_1_201 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1070 K ec_h0 ec_h1 p Q ec8799_5671_1_24 (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_201 (ec8799_5671_1_1193 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1197 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)) ec8799_5671_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_340 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1069 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109951162781600)) (ec8799_5671_1_1195 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1198 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q)) ec8799_5671_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_339 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1077 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 164926744170400)) (ec8799_5671_1_1196 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_674 (Nat.add ec8799_5671_1_484 ec8799_5671_1_813) (Bool.or Bool.true Bool.true) :=
  ec8799_5671_1_679 ec8799_5671_1_484 ec8799_5671_1_813 Bool.true Bool.true (ec8799_5671_1_678 ec8799_5671_1_441 Bool.true (nat_lit 38399) (ec8799_5671_1_682 ec8799_5671_1_118 ec8799_5671_1_61 ec8799_5671_1_230 ec8799_5671_1_254 (ec8799_5671_1_771 (nat_lit 69) ec8799_5671_1_1032) (ec8799_5671_1_680 ec8799_5671_1_29 ec8799_5671_1_242 (nat_lit 100) (ec8799_5671_1_673 ec8799_5671_1_21 ec8799_5671_1_29 ec8799_5671_1_177 ec8799_5671_1_959)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec8799_5671_1_89 ec8799_5671_1_649 (Nat.add ec8799_5671_1_428 ec8799_5671_1_382) ec8799_5671_1_118 ec8799_5671_1_61 (Nat.mul (nat_lit 69) ec8799_5671_1_181) (Nat.mul (nat_lit 100) ec8799_5671_1_138) (ec8799_5671_1_701 ec8799_5671_1_72 ec8799_5671_1_181 (nat_lit 69) (ec8799_5671_1_686 ec8799_5671_1_11 ec8799_5671_1_72 ec8799_5671_1_143 ec8799_5671_1_902)) (ec8799_5671_1_699 ec8799_5671_1_29 ec8799_5671_1_138 (nat_lit 100) (ec8799_5671_1_691 (nat_lit 1) ec8799_5671_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec8799_5671_1_958)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5671_1_684 ec8799_5671_1_428 ec8799_5671_1_382 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_5671_1_684 ec8799_5671_1_118 ec8799_5671_1_341 ec8799_5671_1_235 ec8799_5671_1_262 (ec8799_5671_1_699 ec8799_5671_1_72 ec8799_5671_1_184 (nat_lit 69) (ec8799_5671_1_691 ec8799_5671_1_11 ec8799_5671_1_72 ec8799_5671_1_143 ec8799_5671_1_902)) (ec8799_5671_1_701 ec8799_5671_1_314 ec8799_5671_1_231 (nat_lit 100) (ec8799_5671_1_686 ec8799_5671_1_36 ec8799_5671_1_314 ec8799_5671_1_303 ec8799_5671_1_688)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5671_1_684 ec8799_5671_1_338 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_5671_1_684 ec8799_5671_1_314 ec8799_5671_1_29 ec8799_5671_1_218 ec8799_5671_1_140 (ec8799_5671_1_691 ec8799_5671_1_36 ec8799_5671_1_314 ec8799_5671_1_303 ec8799_5671_1_688) (ec8799_5671_1_686 (nat_lit 1) ec8799_5671_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec8799_5671_1_958) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec8799_5671_1_679 ec8799_5671_1_505 ec8799_5671_1_661 Bool.true Bool.false (ec8799_5671_1_678 ec8799_5671_1_477 Bool.true (nat_lit 99) (ec8799_5671_1_682 ec8799_5671_1_103 ec8799_5671_1_64 ec8799_5671_1_223 ec8799_5671_1_278 (ec8799_5671_1_771 (nat_lit 61479) ec8799_5671_1_1032) (ec8799_5671_1_680 ec8799_5671_1_30 ec8799_5671_1_266 (nat_lit 6400) (ec8799_5671_1_673 ec8799_5671_1_46 ec8799_5671_1_30 ec8799_5671_1_308 ec8799_5671_1_897)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec8799_5671_1_95 ec8799_5671_1_459 (Nat.add ec8799_5671_1_452 ec8799_5671_1_445) ec8799_5671_1_103 ec8799_5671_1_64 (Nat.mul (nat_lit 61479) ec8799_5671_1_124) (Nat.mul (nat_lit 6400) ec8799_5671_1_187) (ec8799_5671_1_577 ec8799_5671_1_72 ec8799_5671_1_124 (nat_lit 61479) (ec8799_5671_1_568 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec8799_5671_1_913)) (ec8799_5671_1_581 ec8799_5671_1_30 ec8799_5671_1_187 (nat_lit 6400) (ec8799_5671_1_567 ec8799_5671_1_0 ec8799_5671_1_30 ec8799_5671_1_175 ec8799_5671_1_861)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5671_1_570 ec8799_5671_1_452 ec8799_5671_1_445 Bool.true Bool.false (ec8799_5671_1_574 ec8799_5671_1_409 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_5671_1_570 ec8799_5671_1_113 ec8799_5671_1_68 ec8799_5671_1_176 ec8799_5671_1_268 (ec8799_5671_1_581 ec8799_5671_1_72 ec8799_5671_1_137 (nat_lit 20493) (ec8799_5671_1_567 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec8799_5671_1_913)) (ec8799_5671_1_577 ec8799_5671_1_31 ec8799_5671_1_216 (nat_lit 12800) (ec8799_5671_1_568 ec8799_5671_1_51 ec8799_5671_1_31 ec8799_5671_1_306 ec8799_5671_1_572)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec8799_5671_1_77 ec8799_5671_1_651 (Nat.add ec8799_5671_1_449 ec8799_5671_1_482) ec8799_5671_1_113 ec8799_5671_1_68 (Nat.mul (nat_lit 20493) ec8799_5671_1_131) (Nat.mul (nat_lit 12800) ec8799_5671_1_188) (ec8799_5671_1_700 ec8799_5671_1_72 ec8799_5671_1_131 (nat_lit 20493) (ec8799_5671_1_693 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec8799_5671_1_957)) (ec8799_5671_1_698 ec8799_5671_1_31 ec8799_5671_1_188 (nat_lit 12800) (ec8799_5671_1_683 ec8799_5671_1_19 ec8799_5671_1_31 ec8799_5671_1_204 ec8799_5671_1_903)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5671_1_690 ec8799_5671_1_449 ec8799_5671_1_482 Bool.true Bool.false (ec8799_5671_1_697 ec8799_5671_1_397 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_5671_1_690 ec8799_5671_1_118 ec8799_5671_1_341 ec8799_5671_1_202 ec8799_5671_1_252 (ec8799_5671_1_698 ec8799_5671_1_72 ec8799_5671_1_125 (nat_lit 69) (ec8799_5671_1_683 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec8799_5671_1_957)) (ec8799_5671_1_700 ec8799_5671_1_314 ec8799_5671_1_215 (nat_lit 100) (ec8799_5671_1_693 ec8799_5671_1_34 ec8799_5671_1_314 ec8799_5671_1_304 ec8799_5671_1_694)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec8799_5671_1_697 ec8799_5671_1_437 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec8799_5671_1_690 ec8799_5671_1_330 ec8799_5671_1_66 ec8799_5671_1_251 ec8799_5671_1_225 (ec8799_5671_1_698 ec8799_5671_1_314 ec8799_5671_1_238 (nat_lit 594) (ec8799_5671_1_683 ec8799_5671_1_34 ec8799_5671_1_314 ec8799_5671_1_304 ec8799_5671_1_694)) (ec8799_5671_1_700 ec8799_5671_1_31 ec8799_5671_1_190 (nat_lit 256) (ec8799_5671_1_693 ec8799_5671_1_19 ec8799_5671_1_31 ec8799_5671_1_204 ec8799_5671_1_903)) ec8799_5671_1_214)))))) (ec8799_5671_1_574 ec8799_5671_1_414 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_5671_1_570 ec8799_5671_1_69 ec8799_5671_1_30 ec8799_5671_1_257 ec8799_5671_1_189 (ec8799_5671_1_581 ec8799_5671_1_31 ec8799_5671_1_229 (nat_lit 6) (ec8799_5671_1_567 ec8799_5671_1_51 ec8799_5671_1_31 ec8799_5671_1_306 ec8799_5671_1_572)) (ec8799_5671_1_568 ec8799_5671_1_0 ec8799_5671_1_30 ec8799_5671_1_175 ec8799_5671_1_861) ec8799_5671_1_104)))))) (ec8799_5671_1_678 ec8799_5671_1_657 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_5671_1_674 ec8799_5671_1_178 ec8799_5671_1_32 ec8799_5671_1_467 ec8799_5671_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec8799_5671_1_674 ec8799_5671_1_65 ec8799_5671_1_30 ec8799_5671_1_267 ec8799_5671_1_261 (ec8799_5671_1_676 ec8799_5671_1_29 ec8799_5671_1_222 (nat_lit 6) (ec8799_5671_1_672 ec8799_5671_1_21 ec8799_5671_1_29 ec8799_5671_1_177 ec8799_5671_1_959)) (ec8799_5671_1_672 ec8799_5671_1_46 ec8799_5671_1_30 ec8799_5671_1_308 ec8799_5671_1_897)) (ec8799_5671_1_673 ec8799_5671_1_94 ec8799_5671_1_32 ec8799_5671_1_471 ec8799_5671_1_671) ec8799_5671_1_210)))

private theorem ec8799_5671_1_1200 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (ec8799_5671_1_91 K ec_h0 ec_h1 Q) (ec8799_5671_1_322 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_530 ec8799_5671_1_547) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1097 K ec_h0 ec_h1 p Q (ec8799_5671_1_91 K ec_h0 ec_h1 Q) (ec8799_5671_1_322 p) ec8799_5671_1_530 ec8799_5671_1_547 (ec8799_5671_1_1079 K ec_h0 ec_h1 p Q (ec8799_5671_1_45 K ec_h0 ec_h1 Q) ec8799_5671_1_521 (nat_lit 4) (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_174 (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_909 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1173 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1175 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1201 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (ec8799_5671_1_91 K ec_h0 ec_h1 Q) (ec8799_5671_1_322 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_528 ec8799_5671_1_543) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1081 K ec_h0 ec_h1 p Q (ec8799_5671_1_91 K ec_h0 ec_h1 Q) (ec8799_5671_1_322 p) ec8799_5671_1_528 ec8799_5671_1_543 (ec8799_5671_1_1093 K ec_h0 ec_h1 p Q (ec8799_5671_1_45 K ec_h0 ec_h1 Q) ec8799_5671_1_520 (nat_lit 4) (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_171 (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_910 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1174 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1176 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1202 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 6399)) ec8799_5671_1_850) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_998 K ec_h0 ec_h1 p Q ec8799_5671_1_850 Bool.false (nat_lit 6399) (ec8799_5671_1_993 K ec_h0 ec_h1 p Q ec8799_5671_1_178 ec8799_5671_1_32 ec8799_5671_1_695 ec8799_5671_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) ec8799_5671_1_65 ec8799_5671_1_30 ec8799_5671_1_385 ec8799_5671_1_432 (ec8799_5671_1_1005 K ec_h0 ec_h1 p Q ec8799_5671_1_29 ec8799_5671_1_367 (nat_lit 6) (ec8799_5671_1_984 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5671_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1356236)) (ec8799_5671_1_1170 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_984 K ec_h0 ec_h1 p Q ec8799_5671_1_54 ec8799_5671_1_30 ec8799_5671_1_310 (ec8799_5671_1_1160 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_978 K ec_h0 ec_h1 p Q ec8799_5671_1_312 ec8799_5671_1_32 (ec8799_5671_1_950 K ec_h0 ec_h1 p Q) (ec8799_5671_1_988 K ec_h0 ec_h1 p Q)) ec8799_5671_1_210)

private theorem ec8799_5671_1_1203 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) ec8799_5671_1_889 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_865 ec8799_5671_1_889) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_865 ec8799_5671_1_889 Bool.false Bool.false (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_858 Bool.false (nat_lit 6399) (ec8799_5671_1_1007 K ec_h0 ec_h1 p Q ec8799_5671_1_178 ec8799_5671_1_32 ec8799_5671_1_709 ec8799_5671_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) ec8799_5671_1_65 ec8799_5671_1_30 ec8799_5671_1_443 ec8799_5671_1_478 (ec8799_5671_1_989 K ec_h0 ec_h1 p Q ec8799_5671_1_29 ec8799_5671_1_392 (nat_lit 6) (ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_6 ec8799_5671_1_29 (ec8799_5671_1_212 K ec_h0 ec_h1 Q) (ec8799_5671_1_1167 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_76 ec8799_5671_1_30 (ec8799_5671_1_507 K ec_h0 ec_h1 Q) (ec8799_5671_1_1155 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_313 ec8799_5671_1_32 (ec8799_5671_1_951 K ec_h0 ec_h1 p Q) (ec8799_5671_1_986 K ec_h0 ec_h1 p Q)) ec8799_5671_1_210))

private theorem ec8799_5671_1_1204 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 6399)) ec8799_5671_1_851) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_992 K ec_h0 ec_h1 p Q ec8799_5671_1_851 Bool.false (nat_lit 6399) (ec8799_5671_1_995 K ec_h0 ec_h1 p Q ec8799_5671_1_178 ec8799_5671_1_32 ec8799_5671_1_685 ec8799_5671_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) ec8799_5671_1_65 ec8799_5671_1_30 ec8799_5671_1_407 ec8799_5671_1_420 (ec8799_5671_1_991 K ec_h0 ec_h1 p Q ec8799_5671_1_29 ec8799_5671_1_378 (nat_lit 6) (ec8799_5671_1_983 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5671_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1338572)) (ec8799_5671_1_1171 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_983 K ec_h0 ec_h1 p Q ec8799_5671_1_44 ec8799_5671_1_30 ec8799_5671_1_309 (ec8799_5671_1_1162 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_313 ec8799_5671_1_32 (ec8799_5671_1_949 K ec_h0 ec_h1 p Q) (ec8799_5671_1_975 K ec_h0 ec_h1 p Q)) ec8799_5671_1_210)

private theorem ec8799_5671_1_1205 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1338572) ec8799_5671_1_334 (Nat.add (Nat.add ec8799_5671_1_1031 ec8799_5671_1_1100) (Nat.mul (Nat.succ n) (Nat.add ec8799_5671_1_600 (Nat.add ec8799_5671_1_366 ec8799_5671_1_534))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_5671_1_1031 ec8799_5671_1_1100) Bool.true → @LT.lt Real Real.instLT (ec8799_5671_1_456 K ec_h0 ec_h1 Q) (ec8799_5671_1_348 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_1031 ec8799_5671_1_1100) (ec8799_5671_1_456 K ec_h0 ec_h1 Q) (ec8799_5671_1_348 p) (Nat.add ec8799_5671_1_366 ec8799_5671_1_534) ec8799_5671_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (ec8799_5671_1_80 K ec_h0 ec_h1 Q) ec8799_5671_1_343 ec8799_5671_1_366 ec8799_5671_1_534 (ec8799_5671_1_985 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5671_1_80 K ec_h0 ec_h1 Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1338572)) (ec8799_5671_1_1172 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1022 K ec_h0 ec_h1 p Q (nat_lit 2) (ec8799_5671_1_1149 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_297 (ec8799_5671_1_348 p) (ec8799_5671_1_915 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1109 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1206 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1338572) ec8799_5671_1_334 (Nat.add (Nat.add ec8799_5671_1_1031 ec8799_5671_1_1100) (Nat.mul (Nat.succ (nat_lit 6399)) (Nat.add ec8799_5671_1_600 (Nat.add ec8799_5671_1_366 ec8799_5671_1_534))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_5671_1_1031 ec8799_5671_1_1100) Bool.true → @LT.lt Real Real.instLT (ec8799_5671_1_456 K ec_h0 ec_h1 Q) (ec8799_5671_1_348 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1205 K ec_h0 ec_h1 p Q (nat_lit 6399)

private theorem ec8799_5671_1_1207 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_963 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_5671_1_1031 ec8799_5671_1_1100) Bool.true → @LT.lt Real Real.instLT (ec8799_5671_1_456 K ec_h0 ec_h1 Q) (ec8799_5671_1_348 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1206 K ec_h0 ec_h1 p Q ((by decide +kernel))

private theorem ec8799_5671_1_1208 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT ec8799_5671_1_101 (ec8799_5671_1_322 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_415 ec8799_5671_1_519) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1052 K ec_h0 ec_h1 p Q ec8799_5671_1_101 (ec8799_5671_1_322 p) ec8799_5671_1_415 ec8799_5671_1_519 (ec8799_5671_1_1056 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_359 (nat_lit 549755813888) (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q ec8799_5671_1_23 ec8799_5671_1_72 (ec8799_5671_1_668 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1186 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1159 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1209 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT ec8799_5671_1_101 (ec8799_5671_1_322 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_400 ec8799_5671_1_516) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1065 K ec_h0 ec_h1 p Q ec8799_5671_1_101 (ec8799_5671_1_322 p) ec8799_5671_1_400 ec8799_5671_1_516 (ec8799_5671_1_1058 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_370 (nat_lit 549755813888) (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q ec8799_5671_1_2 ec8799_5671_1_72 (ec8799_5671_1_670 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1185 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1041 K ec_h0 ec_h1 p Q ec8799_5671_1_234 (ec8799_5671_1_322 p) (ec8799_5671_1_936 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1143 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1210 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_405 ec8799_5671_1_578) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1097 K ec_h0 ec_h1 p Q (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) ec8799_5671_1_405 ec8799_5671_1_578 (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_15 (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_182 (ec8799_5671_1_1194 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_286 (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_967 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1136 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1211 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_384 ec8799_5671_1_580) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1081 K ec_h0 ec_h1 p Q (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) ec8799_5671_1_384 ec8799_5671_1_580 (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_24 (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_201 (ec8799_5671_1_1193 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_282 (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_968 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1137 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1212 :
    @LT.lt Real Real.instLT ec8799_5671_1_111 ec8799_5671_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec8799_5671_1_148 ec8799_5671_1_608 (Nat.add ec8799_5671_1_484 ec8799_5671_1_813) ec8799_5671_1_111 ec8799_5671_1_71 (Nat.mul (nat_lit 3519) ec8799_5671_1_168) (Nat.mul (nat_lit 256) ec8799_5671_1_275) (ec8799_5671_1_680 ec8799_5671_1_72 ec8799_5671_1_168 (nat_lit 3519) (ec8799_5671_1_673 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec8799_5671_1_1021)) (ec8799_5671_1_676 ec8799_5671_1_32 ec8799_5671_1_275 (nat_lit 256) (ec8799_5671_1_672 ec8799_5671_1_94 ec8799_5671_1_32 ec8799_5671_1_471 ec8799_5671_1_671)) (nat_lit 2499) ((by decide +kernel)) ec8799_5671_1_1199

private theorem ec8799_5671_1_1213 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) (Nat.add ec8799_5671_1_522 ec8799_5671_1_486) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1090 K ec_h0 ec_h1 p Q (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q) ec8799_5671_1_522 ec8799_5671_1_486 (ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_171 (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_910 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1174 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_141 (ec8799_5671_1_48 K ec_h0 ec_h1 Q) (ec8799_5671_1_894 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1179 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1214 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) (Nat.add ec8799_5671_1_523 ec8799_5671_1_500) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1087 K ec_h0 ec_h1 p Q (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q) ec8799_5671_1_523 ec8799_5671_1_500 (ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_174 (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_909 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1173 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_122 (ec8799_5671_1_48 K ec_h0 ec_h1 Q) (ec8799_5671_1_895 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1180 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_630 (Nat.add ec8799_5671_1_172 ec8799_5671_1_256) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_5671_1_630 ec8799_5671_1_111 ec8799_5671_1_71 ec8799_5671_1_172 ec8799_5671_1_256 (ec8799_5671_1_639 ec8799_5671_1_72 ec8799_5671_1_128 (nat_lit 3519) (ec8799_5671_1_635 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec8799_5671_1_931)) (ec8799_5671_1_645 ec8799_5671_1_32 ec8799_5671_1_220 (nat_lit 256) (ec8799_5671_1_632 ec8799_5671_1_43 ec8799_5671_1_32 ec8799_5671_1_383 ec8799_5671_1_634)) ec8799_5671_1_1212

private theorem ec8799_5671_1_1216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_630 ec8799_5671_1_419 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_630 (Nat.add ec8799_5671_1_394 ec8799_5671_1_419) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5671_1_630 ec8799_5671_1_394 ec8799_5671_1_419 Bool.true Bool.false ec8799_5671_1_1215

private theorem ec8799_5671_1_1217 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 109951162781600) ec8799_5671_1_340 (Nat.add (Nat.add ec8799_5671_1_1025 ec8799_5671_1_1103) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec8799_5671_1_495) ec8799_5671_1_547)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_5671_1_1025 ec8799_5671_1_1103) s → @LE.le Real Real.instLE (ec8799_5671_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_1025 ec8799_5671_1_1103) (ec8799_5671_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) ec8799_5671_1_547 (Nat.mul (nat_lit 4) ec8799_5671_1_495) (ec8799_5671_1_1175 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1079 K ec_h0 ec_h1 p Q (ec8799_5671_1_48 K ec_h0 ec_h1 Q) ec8799_5671_1_495 (nat_lit 4) (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_122 (ec8799_5671_1_48 K ec_h0 ec_h1 Q) (ec8799_5671_1_895 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1180 K ec_h0 ec_h1 p Q)))

private theorem ec8799_5671_1_1218 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 109951162781600) ec8799_5671_1_340 (Nat.add (Nat.add ec8799_5671_1_1025 ec8799_5671_1_1103) (Nat.mul (Nat.succ (nat_lit 24)) (Nat.add (Nat.mul (nat_lit 4) ec8799_5671_1_495) ec8799_5671_1_547)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_5671_1_1025 ec8799_5671_1_1103) s → @LE.le Real Real.instLE (ec8799_5671_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1217 K ec_h0 ec_h1 p Q (nat_lit 24)

private theorem ec8799_5671_1_1219 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_5671_1_1025 ec8799_5671_1_1103) s → @LE.le Real Real.instLE (ec8799_5671_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1218 K ec_h0 ec_h1 p Q ((by decide +kernel))

private theorem ec8799_5671_1_1220 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109951162781600) ec8799_5671_1_340 (ec8799_5671_1_1038 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_5671_1_1025 ec8799_5671_1_1103) Bool.true → @LE.le Real Real.instLE (ec8799_5671_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1219 K ec_h0 ec_h1 p Q Bool.true

private theorem ec8799_5671_1_1221 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_796 ec8799_5671_1_508) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_796 ec8799_5671_1_508 Bool.false Bool.true (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_789 Bool.false (nat_lit 149) (ec8799_5671_1_1000 K ec_h0 ec_h1 p Q ec8799_5671_1_330 ec8799_5671_1_66 ec8799_5671_1_545 ec8799_5671_1_549 (ec8799_5671_1_989 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_515 (nat_lit 594) (ec8799_5671_1_1147 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_994 K ec_h0 ec_h1 p Q ec8799_5671_1_31 ec8799_5671_1_540 (nat_lit 256) (ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_224 ec8799_5671_1_31 (ec8799_5671_1_842 K ec_h0 ec_h1 Q) (ec8799_5671_1_1133 K ec_h0 ec_h1 p Q))) ec8799_5671_1_214)) (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_463 Bool.true (nat_lit 79142) (ec8799_5671_1_990 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_72 (nat_lit 0) ec8799_5671_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5671_1_980 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_44 ec8799_5671_1_72 (ec8799_5671_1_315 K ec_h0 ec_h1 Q) (ec8799_5671_1_1161 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec8799_5671_1_1222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5671_1_630 (Nat.add ec8799_5671_1_394 ec8799_5671_1_419) (Bool.or Bool.true Bool.false) :=
  ec8799_5671_1_1216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5671_1_630 ec8799_5671_1_371 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_5671_1_630 ec8799_5671_1_32 ec8799_5671_1_164 ec8799_5671_1_217 ec8799_5671_1_206 (ec8799_5671_1_635 ec8799_5671_1_43 ec8799_5671_1_32 ec8799_5671_1_383 ec8799_5671_1_634) (ec8799_5671_1_632 ec8799_5671_1_1 ec8799_5671_1_164 ec8799_5671_1_195 ec8799_5671_1_887) ec8799_5671_1_302))

private theorem ec8799_5671_1_1223 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT ec8799_5671_1_341 ec8799_5671_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_493 ec8799_5671_1_408) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1052 K ec_h0 ec_h1 p Q ec8799_5671_1_341 ec8799_5671_1_119 ec8799_5671_1_493 ec8799_5671_1_408 (ec8799_5671_1_1056 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_453 (nat_lit 100) (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q ec8799_5671_1_153 ec8799_5671_1_314 (ec8799_5671_1_899 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1169 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1053 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_364 (nat_lit 70) (ec8799_5671_1_1191 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1224 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT ec8799_5671_1_341 ec8799_5671_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_487 ec8799_5671_1_412) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1065 K ec_h0 ec_h1 p Q ec8799_5671_1_341 ec8799_5671_1_119 ec8799_5671_1_487 ec8799_5671_1_412 (ec8799_5671_1_1058 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_460 (nat_lit 100) (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q ec8799_5671_1_129 ec8799_5671_1_314 (ec8799_5671_1_898 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1168 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1055 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_376 (nat_lit 70) (ec8799_5671_1_1189 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1225 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_493 ec8799_5671_1_408) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1223 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec8799_5671_1_1226 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_487 ec8799_5671_1_412) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1224 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec8799_5671_1_1227 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) ec8799_5671_1_965 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_869 ec8799_5671_1_965) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_869 ec8799_5671_1_965 Bool.true Bool.true (ec8799_5671_1_1221 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1228 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_573 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_767 ec8799_5671_1_427) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1061 K ec_h0 ec_h1 p Q (ec8799_5671_1_573 K ec_h0 ec_h1 p Q) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) ec8799_5671_1_767 ec8799_5671_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (ec8799_5671_1_322 p) (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) ec8799_5671_1_513 ec8799_5671_1_529 (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q ec8799_5671_1_221 (ec8799_5671_1_322 p) (ec8799_5671_1_937 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1144 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q ec8799_5671_1_253 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_964 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1132 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1045 K ec_h0 ec_h1 p Q ec8799_5671_1_99 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_840 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1178 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1229 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_573 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_768 ec8799_5671_1_425) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1064 K ec_h0 ec_h1 p Q (ec8799_5671_1_573 K ec_h0 ec_h1 p Q) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) ec8799_5671_1_768 ec8799_5671_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (ec8799_5671_1_322 p) (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) ec8799_5671_1_517 ec8799_5671_1_533 (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q ec8799_5671_1_234 (ec8799_5671_1_322 p) (ec8799_5671_1_936 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1143 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q ec8799_5671_1_269 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_962 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1131 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1041 K ec_h0 ec_h1 p Q ec8799_5671_1_96 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_841 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1177 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1230 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_422 ec8799_5671_1_325) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1064 K ec_h0 ec_h1 p Q (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_422 ec8799_5671_1_325 (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q ec8799_5671_1_96 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_841 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1177 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1041 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219902325558800)) (ec8799_5671_1_1190 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1231 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_430 ec8799_5671_1_329) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1061 K ec_h0 ec_h1 p Q (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_430 ec8799_5671_1_329 (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q ec8799_5671_1_99 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_840 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1178 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1045 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109951162781200)) (ec8799_5671_1_1192 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1232 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_768 ec8799_5671_1_425) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1229 K ec_h0 ec_h1 p Q (ec8799_5671_1_565 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1233 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_767 ec8799_5671_1_427) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1228 K ec_h0 ec_h1 p Q (ec8799_5671_1_565 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1234 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_422 ec8799_5671_1_325) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1230 K ec_h0 ec_h1 p Q (ec8799_5671_1_648 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1235 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_430 ec8799_5671_1_329) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1231 K ec_h0 ec_h1 p Q (ec8799_5671_1_648 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1236 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_784 ec8799_5671_1_807) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_784 ec8799_5671_1_807 Bool.false Bool.false (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_774 Bool.false (nat_lit 6399) (ec8799_5671_1_1000 K ec_h0 ec_h1 p Q ec8799_5671_1_164 (ec8799_5671_1_98 p) ec8799_5671_1_501 ec8799_5671_1_557 (ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_144 ec8799_5671_1_164 (ec8799_5671_1_644 K ec_h0 ec_h1 Q) (ec8799_5671_1_1151 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_270 (ec8799_5671_1_98 p) (ec8799_5671_1_879 K ec_h0 ec_h1 Q) (ec8799_5671_1_1127 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1113 p))) (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_800 Bool.false (nat_lit 6399) (ec8799_5671_1_1000 K ec_h0 ec_h1 p Q (ec8799_5671_1_98 p) (ec8799_5671_1_86 p) ec8799_5671_1_554 ec8799_5671_1_584 (ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_270 (ec8799_5671_1_98 p) (ec8799_5671_1_879 K ec_h0 ec_h1 Q) (ec8799_5671_1_1127 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1126 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1114 p)))

private theorem ec8799_5671_1_1237 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) ec8799_5671_1_447 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_705 ec8799_5671_1_447) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1062 K ec_h0 ec_h1 p Q ec8799_5671_1_705 ec8799_5671_1_447 Bool.true Bool.true (ec8799_5671_1_1226 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1238 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_193 K ec_h0 ec_h1 Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_621 ec8799_5671_1_746) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1084 K ec_h0 ec_h1 p Q (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_193 K ec_h0 ec_h1 Q) ec8799_5671_1_621 ec8799_5671_1_746 (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_317 (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_1033 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1073 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1214 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1239 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_193 K ec_h0 ec_h1 Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_616 ec8799_5671_1_743) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1094 K ec_h0 ec_h1 p Q (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_193 K ec_h0 ec_h1 Q) ec8799_5671_1_616 ec8799_5671_1_743 (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_319 (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_1034 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1075 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1213 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1240 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_616 ec8799_5671_1_743) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1239 K ec_h0 ec_h1 p Q (ec8799_5671_1_196 K ec_h0 ec_h1 Q)

private theorem ec8799_5671_1_1241 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_621 ec8799_5671_1_746) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1238 K ec_h0 ec_h1 p Q (ec8799_5671_1_196 K ec_h0 ec_h1 Q)

private theorem ec8799_5671_1_1242 :
    @LT.lt Real Real.instLT ec8799_5671_1_111 ec8799_5671_1_209 :=
  ec8799_5671_1_134 ec8799_5671_1_546 (Nat.add ec8799_5671_1_394 ec8799_5671_1_419) ec8799_5671_1_111 ec8799_5671_1_209 ec8799_5671_1_169 (Nat.mul (nat_lit 256) ec8799_5671_1_183) (ec8799_5671_1_645 ec8799_5671_1_72 ec8799_5671_1_149 (nat_lit 3519) (ec8799_5671_1_632 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec8799_5671_1_931)) (ec8799_5671_1_639 ec8799_5671_1_164 ec8799_5671_1_183 (nat_lit 256) (ec8799_5671_1_635 ec8799_5671_1_1 ec8799_5671_1_164 ec8799_5671_1_195 ec8799_5671_1_887)) (nat_lit 0) ((by decide +kernel)) ec8799_5671_1_1222

private theorem ec8799_5671_1_1243 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_610 K ec_h0 ec_h1 Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_582 ec8799_5671_1_786) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1081 K ec_h0 ec_h1 p Q (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_610 K ec_h0 ec_h1 Q) ec8799_5671_1_582 ec8799_5671_1_786 (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_282 (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_968 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1137 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1090 K ec_h0 ec_h1 p Q (ec8799_5671_1_307 K ec_h0 ec_h1 Q) ec8799_5671_1_335 ec8799_5671_1_602 ec8799_5671_1_494 (ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_293 (ec8799_5671_1_307 K ec_h0 ec_h1 Q) (ec8799_5671_1_1030 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1123 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1092 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_470 (nat_lit 1) (ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_100 ec8799_5671_1_314 (ec8799_5671_1_874 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1183 K ec_h0 ec_h1 p Q))))

private theorem ec8799_5671_1_1244 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_610 K ec_h0 ec_h1 Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_587 ec8799_5671_1_790) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1091 K ec_h0 ec_h1 p Q (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_610 K ec_h0 ec_h1 Q) ec8799_5671_1_587 ec8799_5671_1_790 (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_286 (ec8799_5671_1_754 K ec_h0 ec_h1 p Q) (ec8799_5671_1_967 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1136 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1087 K ec_h0 ec_h1 p Q (ec8799_5671_1_307 K ec_h0 ec_h1 Q) ec8799_5671_1_335 ec8799_5671_1_601 ec8799_5671_1_496 (ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_298 (ec8799_5671_1_307 K ec_h0 ec_h1 Q) (ec8799_5671_1_1029 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1122 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1089 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_479 (nat_lit 1) (ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_85 ec8799_5671_1_314 (ec8799_5671_1_876 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1184 K ec_h0 ec_h1 p Q))))

private theorem ec8799_5671_1_1245 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT ec8799_5671_1_101 (ec8799_5671_1_322 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_387 ec8799_5671_1_547) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1097 K ec_h0 ec_h1 p Q ec8799_5671_1_101 (ec8799_5671_1_322 p) ec8799_5671_1_387 ec8799_5671_1_547 (ec8799_5671_1_1079 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_377 (nat_lit 549755813888) (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109951162781600)) (ec8799_5671_1_1195 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1175 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1246 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT ec8799_5671_1_101 (ec8799_5671_1_322 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_413 ec8799_5671_1_543) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1081 K ec_h0 ec_h1 p Q ec8799_5671_1_101 (ec8799_5671_1_322 p) ec8799_5671_1_413 ec8799_5671_1_543 (ec8799_5671_1_1093 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_374 (nat_lit 549755813888) (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 164926744170400)) (ec8799_5671_1_1196 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1176 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1247 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_664) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1050 K ec_h0 ec_h1 p Q ec8799_5671_1_664 Bool.false (nat_lit 99) (ec8799_5671_1_1234 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1248 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_663) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1051 K ec_h0 ec_h1 p Q ec8799_5671_1_663 Bool.false (nat_lit 99) (ec8799_5671_1_1235 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1249 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_846) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1050 K ec_h0 ec_h1 p Q ec8799_5671_1_846 Bool.false (nat_lit 99) (ec8799_5671_1_1232 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1250 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_848) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1051 K ec_h0 ec_h1 p Q ec8799_5671_1_848 Bool.false (nat_lit 99) (ec8799_5671_1_1233 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1251 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_481 ec8799_5671_1_765) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1009 K ec_h0 ec_h1 p Q ec8799_5671_1_481 ec8799_5671_1_765 Bool.true Bool.true (ec8799_5671_1_998 K ec_h0 ec_h1 p Q ec8799_5671_1_424 Bool.true (nat_lit 83558) (ec8799_5671_1_1004 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_72 (nat_lit 0) ec8799_5671_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5671_1_982 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_978 K ec_h0 ec_h1 p Q ec8799_5671_1_7 ec8799_5671_1_72 ec8799_5671_1_133 (ec8799_5671_1_1165 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec8799_5671_1_998 K ec_h0 ec_h1 p Q ec8799_5671_1_750 Bool.true (nat_lit 1210) (ec8799_5671_1_1004 K ec_h0 ec_h1 p Q ec8799_5671_1_118 ec8799_5671_1_341 ec8799_5671_1_423 ec8799_5671_1_551 (ec8799_5671_1_1005 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_386 (nat_lit 69) (ec8799_5671_1_984 K ec_h0 ec_h1 p Q ec8799_5671_1_7 ec8799_5671_1_72 ec8799_5671_1_133 (ec8799_5671_1_1165 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1024 K ec_h0 ec_h1 p Q (nat_lit 100) (ec8799_5671_1_1141 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec8799_5671_1_1252 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_867) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1080 K ec_h0 ec_h1 p Q ec8799_5671_1_867 Bool.false (nat_lit 99) (ec8799_5671_1_1240 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1253 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_870) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1096 K ec_h0 ec_h1 p Q ec8799_5671_1_870 Bool.false (nat_lit 99) (ec8799_5671_1_1241 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1254 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_342 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_396 ec8799_5671_1_755) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1066 K ec_h0 ec_h1 p Q (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_342 K ec_h0 ec_h1 p Q) ec8799_5671_1_396 ec8799_5671_1_755 (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q ec8799_5671_1_58 (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_730 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1182 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1057 K ec_h0 ec_h1 p Q (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q) ec8799_5671_1_539 ec8799_5671_1_503 (ec8799_5671_1_1045 K ec_h0 ec_h1 p Q ec8799_5671_1_253 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_964 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1132 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1045 K ec_h0 ec_h1 p Q ec8799_5671_1_192 (ec8799_5671_1_48 K ec_h0 ec_h1 Q) (ec8799_5671_1_926 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1157 K ec_h0 ec_h1 p Q)))

private theorem ec8799_5671_1_1255 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_342 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_398 ec8799_5671_1_758) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1059 K ec_h0 ec_h1 p Q (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_342 K ec_h0 ec_h1 p Q) ec8799_5671_1_398 ec8799_5671_1_758 (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q ec8799_5671_1_39 (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_727 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1181 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1060 K ec_h0 ec_h1 p Q (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q) ec8799_5671_1_536 ec8799_5671_1_488 (ec8799_5671_1_1041 K ec_h0 ec_h1 p Q ec8799_5671_1_269 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_962 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1131 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1041 K ec_h0 ec_h1 p Q ec8799_5671_1_207 (ec8799_5671_1_48 K ec_h0 ec_h1 Q) (ec8799_5671_1_925 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1158 K ec_h0 ec_h1 p Q)))

private theorem ec8799_5671_1_1256 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_398 ec8799_5671_1_758) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1255 K ec_h0 ec_h1 p Q (ec8799_5671_1_332 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1257 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_396 ec8799_5671_1_755) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1254 K ec_h0 ec_h1 p Q (ec8799_5671_1_332 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_654 p) (Nat.add ec8799_5671_1_172 ec8799_5671_1_219) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_654 p) ec8799_5671_1_111 ec8799_5671_1_209 ec8799_5671_1_172 ec8799_5671_1_219 (ec8799_5671_1_659 p ec8799_5671_1_72 ec8799_5671_1_128 (nat_lit 3519) (ec8799_5671_1_658 p (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec8799_5671_1_938 p))) (ec8799_5671_1_660 p ec8799_5671_1_164 ec8799_5671_1_206 (nat_lit 256) (ec8799_5671_1_652 p ec8799_5671_1_1 ec8799_5671_1_164 ec8799_5671_1_195 (ec8799_5671_1_888 p))) ec8799_5671_1_1242

private theorem ec8799_5671_1_1259 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) ec8799_5671_1_854 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_677 ec8799_5671_1_854) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1062 K ec_h0 ec_h1 p Q ec8799_5671_1_677 ec8799_5671_1_854 Bool.false Bool.false (ec8799_5671_1_1247 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1260 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) ec8799_5671_1_856 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_681 ec8799_5671_1_856) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1063 K ec_h0 ec_h1 p Q ec8799_5671_1_681 ec8799_5671_1_856 Bool.false Bool.false (ec8799_5671_1_1248 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1261 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_480 ec8799_5671_1_753) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q ec8799_5671_1_480 ec8799_5671_1_753 Bool.true Bool.true (ec8799_5671_1_992 K ec_h0 ec_h1 p Q ec8799_5671_1_440 Bool.true (nat_lit 79142) (ec8799_5671_1_999 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_72 (nat_lit 0) ec8799_5671_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5671_1_981 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_6 ec8799_5671_1_72 ec8799_5671_1_156 (ec8799_5671_1_1166 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec8799_5671_1_992 K ec_h0 ec_h1 p Q ec8799_5671_1_735 Bool.true (nat_lit 1146) (ec8799_5671_1_999 K ec_h0 ec_h1 p Q ec8799_5671_1_118 ec8799_5671_1_341 ec8799_5671_1_426 ec8799_5671_1_538 (ec8799_5671_1_991 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_392 (nat_lit 69) (ec8799_5671_1_983 K ec_h0 ec_h1 p Q ec8799_5671_1_6 ec8799_5671_1_72 ec8799_5671_1_156 (ec8799_5671_1_1166 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1023 K ec_h0 ec_h1 p Q (nat_lit 100) (ec8799_5671_1_1148 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec8799_5671_1_1262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_654 p) ec8799_5671_1_417 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_654 p) (Nat.add ec8799_5671_1_373 ec8799_5671_1_417) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_654 p) ec8799_5671_1_373 ec8799_5671_1_417 Bool.true Bool.false (ec8799_5671_1_1258 p)

private theorem ec8799_5671_1_1263 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_808 ec8799_5671_1_777) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1062 K ec_h0 ec_h1 p Q ec8799_5671_1_808 ec8799_5671_1_777 Bool.false Bool.false (ec8799_5671_1_1050 K ec_h0 ec_h1 p Q ec8799_5671_1_801 Bool.false (nat_lit 99) (ec8799_5671_1_1059 K ec_h0 ec_h1 p Q (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) ec8799_5671_1_553 ec8799_5671_1_589 (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q ec8799_5671_1_276 (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1015 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1118 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1041 K ec_h0 ec_h1 p Q ec8799_5671_1_299 (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1027 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1044 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_604 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1050 K ec_h0 ec_h1 p Q ec8799_5671_1_759 Bool.false (nat_lit 99) (ec8799_5671_1_1059 K ec_h0 ec_h1 p Q (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) (ec8799_5671_1_468 K ec_h0 ec_h1 p Q) ec8799_5671_1_579 ec8799_5671_1_435 (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q ec8799_5671_1_299 (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1027 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1044 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1060 K ec_h0 ec_h1 p Q (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_395 (nat_lit 0) (ec8799_5671_1_1041 K ec_h0 ec_h1 p Q ec8799_5671_1_39 (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_727 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1181 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1054 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_526 K ec_h0 ec_h1 p Q)))

private theorem ec8799_5671_1_1264 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_804 ec8799_5671_1_776) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1063 K ec_h0 ec_h1 p Q ec8799_5671_1_804 ec8799_5671_1_776 Bool.false Bool.false (ec8799_5671_1_1051 K ec_h0 ec_h1 p Q ec8799_5671_1_802 Bool.false (nat_lit 99) (ec8799_5671_1_1066 K ec_h0 ec_h1 p Q (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) ec8799_5671_1_560 ec8799_5671_1_583 (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q ec8799_5671_1_279 (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1016 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1117 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1045 K ec_h0 ec_h1 p Q ec8799_5671_1_300 (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1028 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1046 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_604 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1051 K ec_h0 ec_h1 p Q ec8799_5671_1_756 Bool.false (nat_lit 99) (ec8799_5671_1_1066 K ec_h0 ec_h1 p Q (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) (ec8799_5671_1_468 K ec_h0 ec_h1 p Q) ec8799_5671_1_590 ec8799_5671_1_442 (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q ec8799_5671_1_300 (ec8799_5671_1_591 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1028 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1046 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1057 K ec_h0 ec_h1 p Q (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_393 (nat_lit 0) (ec8799_5671_1_1045 K ec_h0 ec_h1 p Q ec8799_5671_1_58 (ec8799_5671_1_438 K ec_h0 ec_h1 p Q) (ec8799_5671_1_730 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1182 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_526 K ec_h0 ec_h1 p Q)))

private theorem ec8799_5671_1_1265 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) ec8799_5671_1_609 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_873 ec8799_5671_1_609) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1086 K ec_h0 ec_h1 p Q ec8799_5671_1_873 ec8799_5671_1_609 Bool.false Bool.false (ec8799_5671_1_1252 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1266 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) ec8799_5671_1_607 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_872 ec8799_5671_1_607) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1082 K ec_h0 ec_h1 p Q ec8799_5671_1_872 ec8799_5671_1_607 Bool.false Bool.false (ec8799_5671_1_1253 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1267 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_836) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1051 K ec_h0 ec_h1 p Q ec8799_5671_1_836 Bool.false (nat_lit 99) (ec8799_5671_1_1257 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1268 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_837) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1050 K ec_h0 ec_h1 p Q ec8799_5671_1_837 Bool.false (nat_lit 99) (ec8799_5671_1_1256 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1269 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_429 ec8799_5671_1_399) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1085 K ec_h0 ec_h1 p Q (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_429 ec8799_5671_1_399 (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_33 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_724 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1188 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_24 (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_201 (ec8799_5671_1_1193 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1270 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_421 ec8799_5671_1_404) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1083 K ec_h0 ec_h1 p Q (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_421 ec8799_5671_1_404 (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_56 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_726 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1187 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_15 (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) ec8799_5671_1_182 (ec8799_5671_1_1194 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1271 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_429 ec8799_5671_1_399) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1269 K ec_h0 ec_h1 p Q (ec8799_5671_1_648 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1272 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_421 ec8799_5671_1_404) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1270 K ec_h0 ec_h1 p Q (ec8799_5671_1_648 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1273 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_766 ec8799_5671_1_784) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q ec8799_5671_1_766 ec8799_5671_1_784 Bool.false Bool.false (ec8799_5671_1_992 K ec_h0 ec_h1 p Q ec8799_5671_1_748 Bool.false (nat_lit 6399) (ec8799_5671_1_995 K ec_h0 ec_h1 p Q ec8799_5671_1_69 ec8799_5671_1_30 ec8799_5671_1_559 ec8799_5671_1_436 (ec8799_5671_1_991 K ec_h0 ec_h1 p Q ec8799_5671_1_31 ec8799_5671_1_544 (nat_lit 6) (ec8799_5671_1_983 K ec_h0 ec_h1 p Q ec8799_5671_1_224 ec8799_5671_1_31 (ec8799_5671_1_844 K ec_h0 ec_h1 Q) (ec8799_5671_1_1135 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_44 ec8799_5671_1_30 ec8799_5671_1_309 (ec8799_5671_1_1162 K ec_h0 ec_h1 p Q)) ec8799_5671_1_104)) (ec8799_5671_1_992 K ec_h0 ec_h1 p Q ec8799_5671_1_774 Bool.false (nat_lit 6399) (ec8799_5671_1_1001 K ec_h0 ec_h1 p Q ec8799_5671_1_164 (ec8799_5671_1_98 p) ec8799_5671_1_501 ec8799_5671_1_557 (ec8799_5671_1_983 K ec_h0 ec_h1 p Q ec8799_5671_1_144 ec8799_5671_1_164 (ec8799_5671_1_640 K ec_h0 ec_h1 Q) (ec8799_5671_1_1150 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_270 (ec8799_5671_1_98 p) (ec8799_5671_1_880 K ec_h0 ec_h1 Q) (ec8799_5671_1_1125 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1113 p)))

private theorem ec8799_5671_1_1274 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) ec8799_5671_1_911 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_845 ec8799_5671_1_911) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1063 K ec_h0 ec_h1 p Q ec8799_5671_1_845 ec8799_5671_1_911 Bool.false Bool.true (ec8799_5671_1_1267 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1275 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) ec8799_5671_1_912 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_843 ec8799_5671_1_912) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1062 K ec_h0 ec_h1 p Q ec8799_5671_1_843 ec8799_5671_1_912 Bool.false Bool.true (ec8799_5671_1_1268 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1276 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) ec8799_5671_1_1011 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_900 ec8799_5671_1_1011) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1062 K ec_h0 ec_h1 p Q ec8799_5671_1_900 ec8799_5671_1_1011 Bool.false Bool.true (ec8799_5671_1_1263 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1277 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) ec8799_5671_1_1010 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_901 ec8799_5671_1_1010) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1063 K ec_h0 ec_h1 p Q ec8799_5671_1_901 ec8799_5671_1_1010 Bool.false Bool.true (ec8799_5671_1_1264 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1278 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_692) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1096 K ec_h0 ec_h1 p Q ec8799_5671_1_692 Bool.false (nat_lit 99) (ec8799_5671_1_1272 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1279 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_689) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1080 K ec_h0 ec_h1 p Q ec8799_5671_1_689 Bool.false (nat_lit 99) (ec8799_5671_1_1271 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1280 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_745 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_326 ec8799_5671_1_770) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_745 K ec_h0 ec_h1 p Q) ec8799_5671_1_326 ec8799_5671_1_770 (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109951162781200)) (ec8799_5671_1_1192 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1057 K ec_h0 ec_h1 p Q (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) ec8799_5671_1_335 ec8799_5671_1_552 ec8799_5671_1_499 (ec8799_5671_1_1045 K ec_h0 ec_h1 p Q ec8799_5671_1_279 (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1016 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1117 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1053 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_472 (nat_lit 1) (ec8799_5671_1_1045 K ec_h0 ec_h1 p Q ec8799_5671_1_153 ec8799_5671_1_314 (ec8799_5671_1_899 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1169 K ec_h0 ec_h1 p Q))))

private theorem ec8799_5671_1_1281 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_745 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_336 ec8799_5671_1_772) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (ec8799_5671_1_745 K ec_h0 ec_h1 p Q) ec8799_5671_1_336 ec8799_5671_1_772 (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5671_1_653 K ec_h0 ec_h1 p Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219902325558800)) (ec8799_5671_1_1190 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1060 K ec_h0 ec_h1 p Q (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) ec8799_5671_1_335 ec8799_5671_1_564 ec8799_5671_1_498 (ec8799_5671_1_1041 K ec_h0 ec_h1 p Q ec8799_5671_1_276 (ec8799_5671_1_619 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1015 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1118 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1055 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_464 (nat_lit 1) (ec8799_5671_1_1041 K ec_h0 ec_h1 p Q ec8799_5671_1_129 ec8799_5671_1_314 (ec8799_5671_1_898 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1168 K ec_h0 ec_h1 p Q))))

private theorem ec8799_5671_1_1282 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_732 ec8799_5671_1_775) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_732 ec8799_5671_1_775 Bool.false Bool.false (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_713 Bool.false (nat_lit 38399) (ec8799_5671_1_1007 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_29 ec8799_5671_1_515 ec8799_5671_1_406 (ec8799_5671_1_1147 K ec_h0 ec_h1 p Q) (ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_6 ec8799_5671_1_29 (ec8799_5671_1_212 K ec_h0 ec_h1 Q) (ec8799_5671_1_1167 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_757 Bool.false (nat_lit 6399) (ec8799_5671_1_1007 K ec_h0 ec_h1 p Q ec8799_5671_1_69 ec8799_5671_1_30 ec8799_5671_1_559 ec8799_5671_1_473 (ec8799_5671_1_989 K ec_h0 ec_h1 p Q ec8799_5671_1_31 ec8799_5671_1_544 (nat_lit 6) (ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_224 ec8799_5671_1_31 (ec8799_5671_1_842 K ec_h0 ec_h1 Q) (ec8799_5671_1_1133 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_76 ec8799_5671_1_30 (ec8799_5671_1_507 K ec_h0 ec_h1 Q) (ec8799_5671_1_1155 K ec_h0 ec_h1 p Q)) ec8799_5671_1_104))

private theorem ec8799_5671_1_1283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_654 p) (Nat.add ec8799_5671_1_373 ec8799_5671_1_417) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_1262 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_654 p) ec8799_5671_1_379 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_654 p) ec8799_5671_1_164 (ec8799_5671_1_98 p) ec8799_5671_1_183 ec8799_5671_1_220 (ec8799_5671_1_658 p ec8799_5671_1_1 ec8799_5671_1_164 ec8799_5671_1_195 (ec8799_5671_1_888 p)) (ec8799_5671_1_652 p ec8799_5671_1_43 (ec8799_5671_1_98 p) ec8799_5671_1_383 (ec8799_5671_1_655 p)) (ec8799_5671_1_1113 p)))

private theorem ec8799_5671_1_1284 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_806 ec8799_5671_1_855) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1009 K ec_h0 ec_h1 p Q ec8799_5671_1_806 ec8799_5671_1_855 Bool.false Bool.false (ec8799_5671_1_998 K ec_h0 ec_h1 p Q ec8799_5671_1_799 Bool.false (nat_lit 6399) (ec8799_5671_1_993 K ec_h0 ec_h1 p Q ec8799_5671_1_32 ec8799_5671_1_164 ec8799_5671_1_620 ec8799_5671_1_511 (ec8799_5671_1_984 K ec_h0 ec_h1 p Q ec8799_5671_1_312 ec8799_5671_1_32 (ec8799_5671_1_950 K ec_h0 ec_h1 p Q) (ec8799_5671_1_988 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_978 K ec_h0 ec_h1 p Q ec8799_5671_1_186 ec8799_5671_1_164 (ec8799_5671_1_710 K ec_h0 ec_h1 Q) (ec8799_5671_1_1140 K ec_h0 ec_h1 p Q)) ec8799_5671_1_302)) (ec8799_5671_1_1202 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1285 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT ec8799_5671_1_341 ec8799_5671_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_502 ec8799_5671_1_402) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1081 K ec_h0 ec_h1 p Q ec8799_5671_1_341 ec8799_5671_1_119 ec8799_5671_1_502 ec8799_5671_1_402 (ec8799_5671_1_1093 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_462 (nat_lit 100) (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_100 ec8799_5671_1_314 (ec8799_5671_1_874 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1183 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1092 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_362 (nat_lit 70) (ec8799_5671_1_1198 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1286 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT ec8799_5671_1_341 ec8799_5671_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_489 ec8799_5671_1_388) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1097 K ec_h0 ec_h1 p Q ec8799_5671_1_341 ec8799_5671_1_119 ec8799_5671_1_489 ec8799_5671_1_388 (ec8799_5671_1_1079 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_458 (nat_lit 100) (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_85 ec8799_5671_1_314 (ec8799_5671_1_876 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1184 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1089 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_369 (nat_lit 70) (ec8799_5671_1_1197 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1287 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_489 ec8799_5671_1_388) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1286 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec8799_5671_1_1288 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_502 ec8799_5671_1_402) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1285 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec8799_5671_1_1289 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_737 ec8799_5671_1_791) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1009 K ec_h0 ec_h1 p Q ec8799_5671_1_737 ec8799_5671_1_791 Bool.false Bool.false (ec8799_5671_1_998 K ec_h0 ec_h1 p Q ec8799_5671_1_729 Bool.false (nat_lit 6399) (ec8799_5671_1_993 K ec_h0 ec_h1 p Q ec8799_5671_1_69 ec8799_5671_1_30 ec8799_5671_1_524 ec8799_5671_1_431 (ec8799_5671_1_1005 K ec_h0 ec_h1 p Q ec8799_5671_1_31 ec8799_5671_1_504 (nat_lit 6) (ec8799_5671_1_984 K ec_h0 ec_h1 p Q ec8799_5671_1_126 ec8799_5671_1_31 (ec8799_5671_1_642 K ec_h0 ec_h1 Q) (ec8799_5671_1_1145 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_978 K ec_h0 ec_h1 p Q ec8799_5671_1_54 ec8799_5671_1_30 ec8799_5671_1_310 (ec8799_5671_1_1160 K ec_h0 ec_h1 p Q)) ec8799_5671_1_104)) (ec8799_5671_1_998 K ec_h0 ec_h1 p Q ec8799_5671_1_778 Bool.false (nat_lit 149) (ec8799_5671_1_997 K ec_h0 ec_h1 p Q ec8799_5671_1_330 ec8799_5671_1_66 ec8799_5671_1_548 ec8799_5671_1_514 (ec8799_5671_1_1005 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_532 (nat_lit 594) (ec8799_5671_1_1139 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1002 K ec_h0 ec_h1 p Q ec8799_5671_1_31 ec8799_5671_1_497 (nat_lit 256) (ec8799_5671_1_978 K ec_h0 ec_h1 p Q ec8799_5671_1_126 ec8799_5671_1_31 (ec8799_5671_1_642 K ec_h0 ec_h1 Q) (ec8799_5671_1_1145 K ec_h0 ec_h1 p Q))) ec8799_5671_1_214))

private theorem ec8799_5671_1_1290 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_803 ec8799_5671_1_857) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q ec8799_5671_1_803 ec8799_5671_1_857 Bool.false Bool.false (ec8799_5671_1_992 K ec_h0 ec_h1 p Q ec8799_5671_1_795 Bool.false (nat_lit 6399) (ec8799_5671_1_995 K ec_h0 ec_h1 p Q ec8799_5671_1_32 ec8799_5671_1_164 ec8799_5671_1_623 ec8799_5671_1_485 (ec8799_5671_1_983 K ec_h0 ec_h1 p Q ec8799_5671_1_313 ec8799_5671_1_32 (ec8799_5671_1_949 K ec_h0 ec_h1 p Q) (ec8799_5671_1_975 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_144 ec8799_5671_1_164 (ec8799_5671_1_640 K ec_h0 ec_h1 Q) (ec8799_5671_1_1150 K ec_h0 ec_h1 p Q)) ec8799_5671_1_302)) (ec8799_5671_1_1204 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1291 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) ec8799_5671_1_864 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_702 ec8799_5671_1_864) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1086 K ec_h0 ec_h1 p Q ec8799_5671_1_702 ec8799_5671_1_864 Bool.false Bool.false (ec8799_5671_1_1279 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1292 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) ec8799_5671_1_863 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_703 ec8799_5671_1_863) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1082 K ec_h0 ec_h1 p Q ec8799_5671_1_703 ec8799_5671_1_863 Bool.false Bool.false (ec8799_5671_1_1278 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec8799_5671_1_111 (ec8799_5671_1_145 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_134 (ec8799_5671_1_569 p) ec8799_5671_1_667 ec8799_5671_1_111 (ec8799_5671_1_145 p) ec8799_5671_1_169 ec8799_5671_1_248 (ec8799_5671_1_660 p ec8799_5671_1_72 ec8799_5671_1_149 (nat_lit 3519) (ec8799_5671_1_652 p (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec8799_5671_1_938 p))) (ec8799_5671_1_659 p (ec8799_5671_1_98 p) ec8799_5671_1_217 (nat_lit 256) (ec8799_5671_1_658 p ec8799_5671_1_43 (ec8799_5671_1_98 p) ec8799_5671_1_383 (ec8799_5671_1_655 p))) (nat_lit 0) ((by decide +kernel)) (ec8799_5671_1_1283 p)

private theorem ec8799_5671_1_1294 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_573 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_788 ec8799_5671_1_434) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1083 K ec_h0 ec_h1 p Q (ec8799_5671_1_573 K ec_h0 ec_h1 p Q) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) ec8799_5671_1_788 ec8799_5671_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (ec8799_5671_1_322 p) (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) ec8799_5671_1_537 ec8799_5671_1_563 (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_236 (ec8799_5671_1_322 p) (ec8799_5671_1_923 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1163 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_249 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_952 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1152 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_56 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_726 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1187 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1295 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_573 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_787 ec8799_5671_1_439) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1085 K ec_h0 ec_h1 p Q (ec8799_5671_1_573 K ec_h0 ec_h1 p Q) (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) ec8799_5671_1_787 ec8799_5671_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (ec8799_5671_1_322 p) (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) ec8799_5671_1_541 ec8799_5671_1_558 (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_244 (ec8799_5671_1_322 p) (ec8799_5671_1_922 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1164 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_263 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_953 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1153 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_33 (ec8799_5671_1_633 K ec_h0 ec_h1 p Q) (ec8799_5671_1_724 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1188 K ec_h0 ec_h1 p Q))

private theorem ec8799_5671_1_1296 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_787 ec8799_5671_1_439) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1295 K ec_h0 ec_h1 p Q (ec8799_5671_1_565 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1297 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_788 ec8799_5671_1_434) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1294 K ec_h0 ec_h1 p Q (ec8799_5671_1_565 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1298 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) ec8799_5671_1_914 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_706 ec8799_5671_1_914) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1082 K ec_h0 ec_h1 p Q ec8799_5671_1_706 ec8799_5671_1_914 Bool.true Bool.false (ec8799_5671_1_1287 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1299 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) ec8799_5671_1_916 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_704 ec8799_5671_1_916) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1086 K ec_h0 ec_h1 p Q ec8799_5671_1_704 ec8799_5671_1_916 Bool.true Bool.false (ec8799_5671_1_1288 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1300 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_860) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1096 K ec_h0 ec_h1 p Q ec8799_5671_1_860 Bool.false (nat_lit 99) (ec8799_5671_1_1297 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1301 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_859) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1080 K ec_h0 ec_h1 p Q ec8799_5671_1_859 Bool.false (nat_lit 99) (ec8799_5671_1_1296 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_627 p) (Nat.add ec8799_5671_1_172 ec8799_5671_1_219) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_627 p) ec8799_5671_1_111 (ec8799_5671_1_145 p) ec8799_5671_1_172 ec8799_5671_1_219 (ec8799_5671_1_641 p ec8799_5671_1_72 ec8799_5671_1_128 (nat_lit 3519) (ec8799_5671_1_628 p (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec8799_5671_1_930 p))) (ec8799_5671_1_638 p (ec8799_5671_1_98 p) ec8799_5671_1_206 (nat_lit 256) (ec8799_5671_1_629 p ec8799_5671_1_1 (ec8799_5671_1_98 p) ec8799_5671_1_195 (ec8799_5671_1_886 p))) (ec8799_5671_1_1293 p)

private theorem ec8799_5671_1_1303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_627 p) ec8799_5671_1_417 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_627 p) (Nat.add ec8799_5671_1_373 ec8799_5671_1_417) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_627 p) ec8799_5671_1_373 ec8799_5671_1_417 Bool.true Bool.false (ec8799_5671_1_1302 p)

private theorem ec8799_5671_1_1304 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_764 ec8799_5671_1_919) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_764 ec8799_5671_1_919 Bool.true Bool.false (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_747 Bool.true (nat_lit 1146) (ec8799_5671_1_990 K ec_h0 ec_h1 p Q ec8799_5671_1_118 ec8799_5671_1_341 ec8799_5671_1_476 ec8799_5671_1_538 (ec8799_5671_1_989 K ec_h0 ec_h1 p Q ec8799_5671_1_72 ec8799_5671_1_420 (nat_lit 69) (ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_44 ec8799_5671_1_72 (ec8799_5671_1_315 K ec_h0 ec_h1 Q) (ec8799_5671_1_1161 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1022 K ec_h0 ec_h1 p Q (nat_lit 100) (ec8799_5671_1_1149 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_818 ec8799_5671_1_803 Bool.false Bool.false (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_814 Bool.false (nat_lit 6399) (ec8799_5671_1_1007 K ec_h0 ec_h1 p Q (ec8799_5671_1_136 p) (ec8799_5671_1_348 p) ec8799_5671_1_594 ec8799_5671_1_597 (ec8799_5671_1_989 K ec_h0 ec_h1 p Q (ec8799_5671_1_86 p) ec8799_5671_1_585 (nat_lit 2) (ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_289 (ec8799_5671_1_86 p) (ec8799_5671_1_890 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1120 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_297 (ec8799_5671_1_348 p) (ec8799_5671_1_915 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1109 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_273 p))) (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_795 Bool.false (nat_lit 6399) (ec8799_5671_1_1007 K ec_h0 ec_h1 p Q ec8799_5671_1_32 ec8799_5671_1_164 ec8799_5671_1_623 ec8799_5671_1_485 (ec8799_5671_1_977 K ec_h0 ec_h1 p Q ec8799_5671_1_313 ec8799_5671_1_32 (ec8799_5671_1_951 K ec_h0 ec_h1 p Q) (ec8799_5671_1_986 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_985 K ec_h0 ec_h1 p Q ec8799_5671_1_144 ec8799_5671_1_164 (ec8799_5671_1_644 K ec_h0 ec_h1 Q) (ec8799_5671_1_1151 K ec_h0 ec_h1 p Q)) ec8799_5671_1_302)))

private theorem ec8799_5671_1_1305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_627 p) (Nat.add ec8799_5671_1_373 ec8799_5671_1_417) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_1303 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_627 p) ec8799_5671_1_379 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_627 p) (ec8799_5671_1_98 p) (ec8799_5671_1_86 p) ec8799_5671_1_183 ec8799_5671_1_220 (ec8799_5671_1_628 p ec8799_5671_1_1 (ec8799_5671_1_98 p) ec8799_5671_1_195 (ec8799_5671_1_886 p)) (ec8799_5671_1_629 p ec8799_5671_1_43 (ec8799_5671_1_86 p) (ec8799_5671_1_327 p) (ec8799_5671_1_636 p)) (ec8799_5671_1_1114 p)))

private theorem ec8799_5671_1_1306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec8799_5671_1_111 (ec8799_5671_1_132 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_134 (ec8799_5671_1_542 p) ec8799_5671_1_667 ec8799_5671_1_111 (ec8799_5671_1_132 p) ec8799_5671_1_169 ec8799_5671_1_248 (ec8799_5671_1_638 p ec8799_5671_1_72 ec8799_5671_1_149 (nat_lit 3519) (ec8799_5671_1_629 p (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec8799_5671_1_930 p))) (ec8799_5671_1_641 p (ec8799_5671_1_86 p) ec8799_5671_1_217 (nat_lit 256) (ec8799_5671_1_628 p ec8799_5671_1_43 (ec8799_5671_1_86 p) (ec8799_5671_1_327 p) (ec8799_5671_1_636 p))) (nat_lit 0) ((by decide +kernel)) (ec8799_5671_1_1305 p)

private theorem ec8799_5671_1_1307 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_872 ec8799_5671_1_607) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1266 K ec_h0 ec_h1 p Q (ec8799_5671_1_1096 K ec_h0 ec_h1 p Q ec8799_5671_1_588 Bool.false (nat_lit 99) (ec8799_5671_1_1091 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (nat_lit 0) ec8799_5671_1_550 (ec8799_5671_1_1095 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_249 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_952 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1152 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_448 K ec_h0 ec_h1 p Q)))

private theorem ec8799_5671_1_1308 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_873 ec8799_5671_1_609) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1265 K ec_h0 ec_h1 p Q (ec8799_5671_1_1080 K ec_h0 ec_h1 p Q ec8799_5671_1_586 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (nat_lit 0) ec8799_5671_1_556 (ec8799_5671_1_1088 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_263 (ec8799_5671_1_281 K ec_h0 ec_h1 p Q) (ec8799_5671_1_953 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1153 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_448 K ec_h0 ec_h1 p Q)))

private theorem ec8799_5671_1_1309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_714 p) (Nat.add ec8799_5671_1_185 ec8799_5671_1_227) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5671_1_714 p) ec8799_5671_1_111 (ec8799_5671_1_132 p) ec8799_5671_1_185 ec8799_5671_1_227 (ec8799_5671_1_721 p ec8799_5671_1_72 ec8799_5671_1_159 (nat_lit 3519) (ec8799_5671_1_718 p (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31224)) (ec8799_5671_1_973 p))) (ec8799_5671_1_722 p (ec8799_5671_1_86 p) ec8799_5671_1_197 (nat_lit 256) (ec8799_5671_1_715 p ec8799_5671_1_13 (ec8799_5671_1_86 p) ec8799_5671_1_208 (ec8799_5671_1_920 p))) (ec8799_5671_1_1306 p)

private theorem ec8799_5671_1_1310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_714 p) (Nat.mul (Nat.succ (nat_lit 1)) ec8799_5671_1_361) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_723 p ec8799_5671_1_361 Bool.true (nat_lit 1) (ec8799_5671_1_1309 p)

private theorem ec8799_5671_1_1311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_714 p) ec8799_5671_1_444 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_714 p) (Nat.add ec8799_5671_1_416 ec8799_5671_1_444) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5671_1_714 p) ec8799_5671_1_416 ec8799_5671_1_444 Bool.true Bool.false (ec8799_5671_1_1310 p)

private theorem ec8799_5671_1_1312 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_817 ec8799_5671_1_928) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1009 K ec_h0 ec_h1 p Q ec8799_5671_1_817 ec8799_5671_1_928 Bool.false Bool.false (ec8799_5671_1_998 K ec_h0 ec_h1 p Q ec8799_5671_1_812 Bool.false (nat_lit 6399) (ec8799_5671_1_993 K ec_h0 ec_h1 p Q (ec8799_5671_1_136 p) (ec8799_5671_1_348 p) ec8799_5671_1_599 ec8799_5671_1_592 (ec8799_5671_1_1005 K ec_h0 ec_h1 p Q (ec8799_5671_1_86 p) ec8799_5671_1_576 (nat_lit 2) (ec8799_5671_1_984 K ec_h0 ec_h1 p Q ec8799_5671_1_285 (ec8799_5671_1_86 p) (ec8799_5671_1_891 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1119 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_978 K ec_h0 ec_h1 p Q ec8799_5671_1_295 (ec8799_5671_1_348 p) (ec8799_5671_1_918 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1111 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_273 p))) (ec8799_5671_1_1284 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1313 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_752 ec8799_5671_1_904) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_752 ec8799_5671_1_904 Bool.false Bool.false (ec8799_5671_1_1008 K ec_h0 ec_h1 p Q ec8799_5671_1_736 Bool.false (nat_lit 6399) (ec8799_5671_1_1000 K ec_h0 ec_h1 p Q (ec8799_5671_1_80 K ec_h0 ec_h1 Q) (ec8799_5671_1_86 p) ec8799_5671_1_378 ec8799_5671_1_584 (ec8799_5671_1_977 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5671_1_80 K ec_h0 ec_h1 Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1338572)) (ec8799_5671_1_1172 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1126 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_35 p) hq.2 (ec8799_5671_1_53 K ec_h0 ec_h1 Q)))) (ec8799_5671_1_1236 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1314 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_818 ec8799_5671_1_927) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q ec8799_5671_1_818 ec8799_5671_1_927 Bool.false Bool.false (ec8799_5671_1_992 K ec_h0 ec_h1 p Q ec8799_5671_1_814 Bool.false (nat_lit 6399) (ec8799_5671_1_995 K ec_h0 ec_h1 p Q (ec8799_5671_1_136 p) (ec8799_5671_1_348 p) ec8799_5671_1_594 ec8799_5671_1_597 (ec8799_5671_1_991 K ec_h0 ec_h1 p Q (ec8799_5671_1_86 p) ec8799_5671_1_585 (nat_lit 2) (ec8799_5671_1_983 K ec_h0 ec_h1 p Q ec8799_5671_1_289 (ec8799_5671_1_86 p) (ec8799_5671_1_892 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1121 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_297 (ec8799_5671_1_348 p) (ec8799_5671_1_917 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1110 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_273 p))) (ec8799_5671_1_1290 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1315 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_446 ec8799_5671_1_707) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1063 K ec_h0 ec_h1 p Q ec8799_5671_1_446 ec8799_5671_1_707 Bool.true Bool.true (ec8799_5671_1_1051 K ec_h0 ec_h1 p Q ec8799_5671_1_391 Bool.true (nat_lit 27487790694329) (ec8799_5671_1_1052 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_72 (nat_lit 0) ec8799_5671_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1191 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec8799_5671_1_1225 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1316 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_705 ec8799_5671_1_447) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1237 K ec_h0 ec_h1 p Q (ec8799_5671_1_1050 K ec_h0 ec_h1 p Q ec8799_5671_1_410 Bool.true (nat_lit 54975581388729) (ec8799_5671_1_1065 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_72 (nat_lit 0) ec8799_5671_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1189 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec8799_5671_1_1317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_714 p) (Nat.add ec8799_5671_1_416 ec8799_5671_1_444) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_1311 p (ec8799_5671_1_723 p ec8799_5671_1_403 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5671_1_714 p) (ec8799_5671_1_136 p) (ec8799_5671_1_348 p) ec8799_5671_1_246 ec8799_5671_1_228 (ec8799_5671_1_721 p (ec8799_5671_1_86 p) ec8799_5671_1_200 (nat_lit 2) (ec8799_5671_1_718 p ec8799_5671_1_13 (ec8799_5671_1_86 p) ec8799_5671_1_208 (ec8799_5671_1_920 p))) (ec8799_5671_1_715 p ec8799_5671_1_59 (ec8799_5671_1_348 p) (ec8799_5671_1_337 p) (ec8799_5671_1_711 p)) (ec8799_5671_1_273 p)))

private theorem ec8799_5671_1_1318 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_796 ec8799_5671_1_849) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q ec8799_5671_1_796 ec8799_5671_1_849 Bool.false Bool.true (ec8799_5671_1_992 K ec_h0 ec_h1 p Q ec8799_5671_1_789 Bool.false (nat_lit 149) (ec8799_5671_1_1001 K ec_h0 ec_h1 p Q ec8799_5671_1_330 ec8799_5671_1_66 ec8799_5671_1_545 ec8799_5671_1_549 (ec8799_5671_1_991 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_515 (nat_lit 594) (ec8799_5671_1_1146 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_996 K ec_h0 ec_h1 p Q ec8799_5671_1_31 ec8799_5671_1_540 (nat_lit 256) (ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_224 ec8799_5671_1_31 (ec8799_5671_1_844 K ec_h0 ec_h1 Q) (ec8799_5671_1_1135 K ec_h0 ec_h1 p Q))) ec8799_5671_1_214)) (ec8799_5671_1_1261 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1319 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) ec8799_5671_1_906 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_821 ec8799_5671_1_906) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1063 K ec_h0 ec_h1 p Q ec8799_5671_1_821 ec8799_5671_1_906 Bool.true Bool.false (ec8799_5671_1_1315 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1320 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) ec8799_5671_1_905 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_822 ec8799_5671_1_905) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1062 K ec_h0 ec_h1 p Q ec8799_5671_1_822 ec8799_5671_1_905 Bool.true Bool.false (ec8799_5671_1_1316 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec8799_5671_1_111 (ec8799_5671_1_380 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 31224) ec8799_5671_1_87 (ec8799_5671_1_669 p) (Nat.add ec8799_5671_1_416 ec8799_5671_1_444) ec8799_5671_1_111 (ec8799_5671_1_380 p) (Nat.mul (nat_lit 3519) ec8799_5671_1_155) (Nat.mul (nat_lit 128) ec8799_5671_1_233) (ec8799_5671_1_722 p ec8799_5671_1_72 ec8799_5671_1_155 (nat_lit 3519) (ec8799_5671_1_715 p (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31224)) (ec8799_5671_1_973 p))) (ec8799_5671_1_721 p (ec8799_5671_1_348 p) ec8799_5671_1_233 (nat_lit 128) (ec8799_5671_1_718 p ec8799_5671_1_59 (ec8799_5671_1_348 p) (ec8799_5671_1_337 p) (ec8799_5671_1_711 p))) (nat_lit 1) ((by decide +kernel)) (ec8799_5671_1_1317 p)

private theorem ec8799_5671_1_1322 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) ec8799_5671_1_1018 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_924 ec8799_5671_1_1018) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q ec8799_5671_1_924 ec8799_5671_1_1018 Bool.true Bool.false (ec8799_5671_1_1318 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) (Nat.add ec8799_5671_1_243 ec8799_5671_1_301) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_829 p ec8799_5671_1_111 (ec8799_5671_1_380 p) ec8799_5671_1_243 ec8799_5671_1_301 (ec8799_5671_1_833 p ec8799_5671_1_72 ec8799_5671_1_179 (nat_lit 3519) (ec8799_5671_1_827 p (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 350680)) (ec8799_5671_1_1105 p))) (ec8799_5671_1_831 p (ec8799_5671_1_348 p) ec8799_5671_1_284 (nat_lit 128) (ec8799_5671_1_826 p ec8799_5671_1_78 (ec8799_5671_1_348 p) ec8799_5671_1_662 (ec8799_5671_1_825 p))) (ec8799_5671_1_1321 p)

private theorem ec8799_5671_1_1324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) (Nat.mul (Nat.succ (nat_lit 9)) ec8799_5671_1_490) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_830 p ec8799_5671_1_490 Bool.true (nat_lit 9) (ec8799_5671_1_1323 p)

private theorem ec8799_5671_1_1325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) ec8799_5671_1_272 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) (Nat.add ec8799_5671_1_527 ec8799_5671_1_272) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_835 p ec8799_5671_1_527 ec8799_5671_1_272 Bool.true Bool.true (ec8799_5671_1_1324 p)

private theorem ec8799_5671_1_1326 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_720 ec8799_5671_1_896) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q ec8799_5671_1_720 ec8799_5671_1_896 Bool.false Bool.false (ec8799_5671_1_992 K ec_h0 ec_h1 p Q ec8799_5671_1_708 Bool.false (nat_lit 38399) (ec8799_5671_1_995 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_29 ec8799_5671_1_515 ec8799_5671_1_366 (ec8799_5671_1_1146 K ec_h0 ec_h1 p Q) (ec8799_5671_1_976 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5671_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1338572)) (ec8799_5671_1_1171 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec8799_5671_1_1273 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1327 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_733 ec8799_5671_1_893) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1009 K ec_h0 ec_h1 p Q ec8799_5671_1_733 ec8799_5671_1_893 Bool.false Bool.false (ec8799_5671_1_998 K ec_h0 ec_h1 p Q ec8799_5671_1_719 Bool.false (nat_lit 38399) (ec8799_5671_1_993 K ec_h0 ec_h1 p Q ec8799_5671_1_314 ec8799_5671_1_29 ec8799_5671_1_532 ec8799_5671_1_372 (ec8799_5671_1_1139 K ec_h0 ec_h1 p Q) (ec8799_5671_1_978 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5671_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1356236)) (ec8799_5671_1_1170 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec8799_5671_1_1289 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1328 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) ec8799_5671_1_1017 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_947 ec8799_5671_1_1017) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q ec8799_5671_1_947 ec8799_5671_1_1017 Bool.false Bool.false (ec8799_5671_1_1326 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) (Nat.add ec8799_5671_1_527 ec8799_5671_1_272) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_1325 p (ec8799_5671_1_830 p ec8799_5671_1_247 Bool.true (nat_lit 245) (ec8799_5671_1_829 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_72 (nat_lit 0) ec8799_5671_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5671_1_828 p)) (ec8799_5671_1_1108 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec8799_5671_1_1330 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) ec8799_5671_1_1019 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_948 ec8799_5671_1_1019) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1009 K ec_h0 ec_h1 p Q ec8799_5671_1_948 ec8799_5671_1_1019 Bool.false Bool.false (ec8799_5671_1_1327 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1331 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_820 ec8799_5671_1_907) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1086 K ec_h0 ec_h1 p Q ec8799_5671_1_820 ec8799_5671_1_907 Bool.false Bool.false (ec8799_5671_1_1080 K ec_h0 ec_h1 p Q ec8799_5671_1_815 Bool.false (nat_lit 99) (ec8799_5671_1_1094 K ec_h0 ec_h1 p Q (ec8799_5671_1_307 K ec_h0 ec_h1 Q) (ec8799_5671_1_277 K ec_h0 ec_h1 Q) ec8799_5671_1_593 ec8799_5671_1_617 (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_293 (ec8799_5671_1_307 K ec_h0 ec_h1 Q) (ec8799_5671_1_1030 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1123 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1077 K ec_h0 ec_h1 p Q ec8799_5671_1_319 (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_1034 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1075 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_292 K ec_h0 ec_h1 Q))) (ec8799_5671_1_1308 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1332 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_823 ec8799_5671_1_908) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1082 K ec_h0 ec_h1 p Q ec8799_5671_1_823 ec8799_5671_1_908 Bool.false Bool.false (ec8799_5671_1_1096 K ec_h0 ec_h1 p Q ec8799_5671_1_816 Bool.false (nat_lit 99) (ec8799_5671_1_1084 K ec_h0 ec_h1 p Q (ec8799_5671_1_307 K ec_h0 ec_h1 Q) (ec8799_5671_1_277 K ec_h0 ec_h1 Q) ec8799_5671_1_596 ec8799_5671_1_625 (ec8799_5671_1_1074 K ec_h0 ec_h1 p Q ec8799_5671_1_298 (ec8799_5671_1_307 K ec_h0 ec_h1 Q) (ec8799_5671_1_1029 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1122 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1069 K ec_h0 ec_h1 p Q ec8799_5671_1_317 (ec8799_5671_1_277 K ec_h0 ec_h1 Q) (ec8799_5671_1_1033 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1073 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_292 K ec_h0 ec_h1 Q))) (ec8799_5671_1_1307 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1333 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_865 ec8799_5671_1_889) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1203 K ec_h0 ec_h1 p Q (ec8799_5671_1_1282 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1334 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) ec8799_5671_1_1013 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_970 ec8799_5671_1_1013) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1082 K ec_h0 ec_h1 p Q ec8799_5671_1_970 ec8799_5671_1_1013 Bool.false Bool.true (ec8799_5671_1_1332 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1335 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) ec8799_5671_1_1012 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_971 ec8799_5671_1_1012) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1086 K ec_h0 ec_h1 p Q ec8799_5671_1_971 ec8799_5671_1_1012 Bool.false Bool.true (ec8799_5671_1_1331 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1336 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) ec8799_5671_1_954 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_966 ec8799_5671_1_954) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_966 ec8799_5671_1_954 Bool.false Bool.false (ec8799_5671_1_1333 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1337 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_677 ec8799_5671_1_854) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1259 K ec_h0 ec_h1 p Q (ec8799_5671_1_1249 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1338 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_681 ec8799_5671_1_856) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1260 K ec_h0 ec_h1 p Q (ec8799_5671_1_1250 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_828 p) (Nat.add ec8799_5671_1_666 ec8799_5671_1_665) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5671_1_835 p ec8799_5671_1_666 ec8799_5671_1_665 Bool.true Bool.true (ec8799_5671_1_835 p ec8799_5671_1_290 ec8799_5671_1_506 Bool.false Bool.true (ec8799_5671_1_830 p ec8799_5671_1_258 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5671_1_828 p) ec8799_5671_1_115 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_237 (nat_lit 0) (ec8799_5671_1_827 p ec8799_5671_1_3 ec8799_5671_1_115 ec8799_5671_1_170 (ec8799_5671_1_1037 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_5671_1_828 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec8799_5671_1_115 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec8799_5671_1_830 p ec8799_5671_1_466 Bool.true (nat_lit 4991) (ec8799_5671_1_829 p ec8799_5671_1_331 ec8799_5671_1_120 ec8799_5671_1_288 ec8799_5671_1_240 (ec8799_5671_1_833 p ec8799_5671_1_314 ec8799_5671_1_255 (nat_lit 10) (ec8799_5671_1_827 p ec8799_5671_1_40 ec8799_5671_1_314 ec8799_5671_1_347 (ec8799_5671_1_1014 p))) (ec8799_5671_1_831 p ec8799_5671_1_72 ec8799_5671_1_199 (nat_lit 7) (ec8799_5671_1_1108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec8799_5671_1_49 ec8799_5671_1_535 (Nat.add ec8799_5671_1_173 ec8799_5671_1_130) ec8799_5671_1_331 ec8799_5671_1_120 (Nat.mul (nat_lit 10) ec8799_5671_1_152) (Nat.mul (nat_lit 7) ec8799_5671_1_88) (ec8799_5671_1_613 ec8799_5671_1_314 ec8799_5671_1_152 (nat_lit 10) (ec8799_5671_1_612 ec8799_5671_1_27 ec8799_5671_1_314 ec8799_5671_1_180 ec8799_5671_1_606)) (ec8799_5671_1_622 ec8799_5671_1_72 ec8799_5671_1_88 (nat_lit 7) (ec8799_5671_1_605 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec8799_5671_1_884)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_5671_1_611 ec8799_5671_1_341 ec8799_5671_1_119 ec8799_5671_1_173 ec8799_5671_1_130 (ec8799_5671_1_622 ec8799_5671_1_314 ec8799_5671_1_157 (nat_lit 100) (ec8799_5671_1_605 ec8799_5671_1_27 ec8799_5671_1_314 ec8799_5671_1_180 ec8799_5671_1_606)) (ec8799_5671_1_613 ec8799_5671_1_72 ec8799_5671_1_90 (nat_lit 70) (ec8799_5671_1_612 (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec8799_5671_1_884)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec8799_5671_1_1329 p)

private theorem ec8799_5671_1_1340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec8799_5671_1_483 (ec8799_5671_1_348 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 350680) ec8799_5671_1_151 (ec8799_5671_1_810 p) (Nat.add ec8799_5671_1_666 ec8799_5671_1_665) ec8799_5671_1_483 (ec8799_5671_1_348 p) (Nat.add ec8799_5671_1_226 ec8799_5671_1_287) (ec8799_5671_1_160 ec8799_5671_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5671_1_828 p) ec8799_5671_1_115 ec8799_5671_1_344 ec8799_5671_1_226 ec8799_5671_1_287 (ec8799_5671_1_826 p ec8799_5671_1_3 ec8799_5671_1_115 ec8799_5671_1_170 (ec8799_5671_1_1037 p)) (ec8799_5671_1_831 p ec8799_5671_1_314 ec8799_5671_1_264 (nat_lit 39) (ec8799_5671_1_826 p ec8799_5671_1_40 ec8799_5671_1_314 ec8799_5671_1_347 (ec8799_5671_1_1014 p)))) (ec8799_5671_1_827 p ec8799_5671_1_78 (ec8799_5671_1_348 p) ec8799_5671_1_662 (ec8799_5671_1_825 p)) (nat_lit 1279) ((by decide +kernel)) (ec8799_5671_1_1339 p)

private theorem ec8799_5671_1_1341 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → ec8799_5671_1_333 p ec8799_5671_1_101 → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec8799_5671_1_333 p ec8799_5671_1_101) (ec8799_5671_1_348 p) ec8799_5671_1_483 (ec8799_5671_1_38 (nat_lit 39) (ec8799_5671_1_322 p) ec8799_5671_1_72 (ec8799_5671_1_510 K ec_h0 ec_h1 p Q hq)) (ec8799_5671_1_1340 p)

private theorem ec8799_5671_1_1342 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT ec8799_5671_1_101 (ec8799_5671_1_322 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_345 p ec8799_5671_1_101 (ec8799_5671_1_1341 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1343 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_869 ec8799_5671_1_965) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1227 K ec_h0 ec_h1 p Q (ec8799_5671_1_1304 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1344 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) ec8799_5671_1_1100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_1031 ec8799_5671_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1006 K ec_h0 ec_h1 p Q ec8799_5671_1_1031 ec8799_5671_1_1100 Bool.true Bool.false (ec8799_5671_1_1343 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1345 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_702 ec8799_5671_1_864) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1291 K ec_h0 ec_h1 p Q (ec8799_5671_1_1301 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1346 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_703 ec8799_5671_1_863) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1292 K ec_h0 ec_h1 p Q (ec8799_5671_1_1300 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1347 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_415 ec8799_5671_1_519) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1208 K ec_h0 ec_h1 p Q (ec8799_5671_1_1342 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1348 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_400 ec8799_5671_1_516) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1209 K ec_h0 ec_h1 p Q (ec8799_5671_1_1342 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1349 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 99)) ec8799_5671_1_717) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1050 K ec_h0 ec_h1 p Q ec8799_5671_1_717 Bool.true (nat_lit 99) (ec8799_5671_1_1348 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1350 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 49)) ec8799_5671_1_716) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1051 K ec_h0 ec_h1 p Q ec8799_5671_1_716 Bool.true (nat_lit 49) (ec8799_5671_1_1347 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1351 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) ec8799_5671_1_838 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_734 ec8799_5671_1_838) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1062 K ec_h0 ec_h1 p Q ec8799_5671_1_734 ec8799_5671_1_838 Bool.true Bool.false (ec8799_5671_1_1349 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1352 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) ec8799_5671_1_839 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_731 ec8799_5671_1_839) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1063 K ec_h0 ec_h1 p Q ec8799_5671_1_731 ec8799_5671_1_839 Bool.true Bool.false (ec8799_5671_1_1350 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1353 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_924 ec8799_5671_1_1018) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1322 K ec_h0 ec_h1 p Q (ec8799_5671_1_1314 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1354 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_387 ec8799_5671_1_547) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1245 K ec_h0 ec_h1 p Q (ec8799_5671_1_1342 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1355 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_413 ec8799_5671_1_543) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1246 K ec_h0 ec_h1 p Q (ec8799_5671_1_1342 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1356 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) ec8799_5671_1_1101 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_1098 ec8799_5671_1_1101) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q ec8799_5671_1_1098 ec8799_5671_1_1101 Bool.true Bool.false (ec8799_5671_1_1353 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1357 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 49)) ec8799_5671_1_725) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1096 K ec_h0 ec_h1 p Q ec8799_5671_1_725 Bool.true (nat_lit 49) (ec8799_5671_1_1354 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1358 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 74)) ec8799_5671_1_728) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1080 K ec_h0 ec_h1 p Q ec8799_5671_1_728 Bool.true (nat_lit 74) (ec8799_5671_1_1355 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1359 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) ec8799_5671_1_933 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_738 ec8799_5671_1_933) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1086 K ec_h0 ec_h1 p Q ec8799_5671_1_738 ec8799_5671_1_933 Bool.true Bool.true (ec8799_5671_1_1358 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1360 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) ec8799_5671_1_932 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_741 ec8799_5671_1_932) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1082 K ec_h0 ec_h1 p Q ec8799_5671_1_741 ec8799_5671_1_932 Bool.true Bool.true (ec8799_5671_1_1357 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1361 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_966 ec8799_5671_1_954) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1336 K ec_h0 ec_h1 p Q (ec8799_5671_1_1313 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1362 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_822 ec8799_5671_1_905) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1320 K ec_h0 ec_h1 p Q (ec8799_5671_1_1337 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1363 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_821 ec8799_5671_1_906) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1319 K ec_h0 ec_h1 p Q (ec8799_5671_1_1338 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1364 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_706 ec8799_5671_1_914) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1298 K ec_h0 ec_h1 p Q (ec8799_5671_1_1346 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1365 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_704 ec8799_5671_1_916) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1299 K ec_h0 ec_h1 p Q (ec8799_5671_1_1345 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1366 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) ec8799_5671_1_1067 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1042 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_969 ec8799_5671_1_1067) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1063 K ec_h0 ec_h1 p Q ec8799_5671_1_969 ec8799_5671_1_1067 Bool.true Bool.true (ec8799_5671_1_1363 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1367 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) ec8799_5671_1_1068 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1049 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_972 ec8799_5671_1_1068) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1062 K ec_h0 ec_h1 p Q ec8799_5671_1_972 ec8799_5671_1_1068 Bool.true Bool.true (ec8799_5671_1_1362 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1368 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_980 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_1031 ec8799_5671_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1344 K ec_h0 ec_h1 p Q (ec8799_5671_1_1361 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1369 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT (ec8799_5671_1_456 K ec_h0 ec_h1 Q) (ec8799_5671_1_348 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1207 K ec_h0 ec_h1 p Q (ec8799_5671_1_1368 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1370 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → ec8799_5671_1_333 p (ec8799_5671_1_91 K ec_h0 ec_h1 Q) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec8799_5671_1_333 p (ec8799_5671_1_91 K ec_h0 ec_h1 Q)) (ec8799_5671_1_348 p) (ec8799_5671_1_456 K ec_h0 ec_h1 Q) (ec8799_5671_1_418 p (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_510 K ec_h0 ec_h1 p Q hq)) (ec8799_5671_1_1369 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1371 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT (ec8799_5671_1_91 K ec_h0 ec_h1 Q) (ec8799_5671_1_322 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_345 p (ec8799_5671_1_91 K ec_h0 ec_h1 Q) (ec8799_5671_1_1370 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1372 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_530 ec8799_5671_1_547) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1200 K ec_h0 ec_h1 p Q (ec8799_5671_1_1371 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1373 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_528 ec8799_5671_1_543) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1201 K ec_h0 ec_h1 p Q (ec8799_5671_1_1371 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1374 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 24)) ec8799_5671_1_780) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1096 K ec_h0 ec_h1 p Q ec8799_5671_1_780 Bool.true (nat_lit 24) (ec8799_5671_1_1372 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1375 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 24)) ec8799_5671_1_779) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1080 K ec_h0 ec_h1 p Q ec8799_5671_1_779 Bool.true (nat_lit 24) (ec8799_5671_1_1373 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1376 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) ec8799_5671_1_882 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_793 ec8799_5671_1_882) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_5671_1_1086 K ec_h0 ec_h1 p Q ec8799_5671_1_793 ec8799_5671_1_882 Bool.true Bool.true (ec8799_5671_1_1375 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1380 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_998 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1381 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_126 (ec8799_5671_1_642 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1154 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1382 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) ec8799_5671_1_285 (ec8799_5671_1_891 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1130 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1383 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_328 ec8799_5671_1_285) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1128 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1384 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1356236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1356236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1356236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_328 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_984 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1385 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1356236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1356236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1356236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_328 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_978 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1386 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_997 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1387 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1009 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1388 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_5671_1_646 K ec_h0 ec_h1 p Q) (ec8799_5671_1_618 K ec_h0 ec_h1 p Q) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec8799_5671_1_603 K ec_h0 ec_h1 p Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_5671_1_646 K ec_h0 ec_h1 p Q) (ec8799_5671_1_618 K ec_h0 ec_h1 p Q)) ↦ ec8799_5671_1_74 (ec8799_5671_1_646 K ec_h0 ec_h1 p Q) (ec8799_5671_1_603 K ec_h0 ec_h1 p Q) (ec8799_5671_1_647 K ec_h0 ec_h1 p Q) h

private theorem ec8799_5671_1_1389 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_5671_1_646 K ec_h0 ec_h1 p Q) (ec8799_5671_1_618 K ec_h0 ec_h1 p Q) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_5671_1_646 K ec_h0 ec_h1 p Q) (ec8799_5671_1_618 K ec_h0 ec_h1 p Q)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1356236) ec8799_5671_1_328 (ec8799_5671_1_960 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_1099 ec8799_5671_1_1102) (ec8799_5671_1_1387 K ec_h0 ec_h1 p Q ec8799_5671_1_1099 ec8799_5671_1_1102 Bool.true Bool.false (ec8799_5671_1_1387 K ec_h0 ec_h1 p Q ec8799_5671_1_921 ec8799_5671_1_1020 Bool.true Bool.false (ec8799_5671_1_1387 K ec_h0 ec_h1 p Q ec8799_5671_1_782 ec8799_5671_1_853 Bool.false Bool.true (ec8799_5671_1_1380 K ec_h0 ec_h1 p Q ec8799_5671_1_773 Bool.false (nat_lit 6399) (ec8799_5671_1_1386 K ec_h0 ec_h1 p Q (ec8799_5671_1_1379 K ec_h0 ec_h1 Q) (ec8799_5671_1_86 p) ec8799_5671_1_457 ec8799_5671_1_575 (ec8799_5671_1_1384 K ec_h0 ec_h1 p Q ec8799_5671_1_79 (ec8799_5671_1_1379 K ec_h0 ec_h1 Q) ec8799_5671_1_465 (ec8799_5671_1_1381 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1383 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec8799_5671_1_1378 K ec_h0 ec_h1 Q) (ec8799_5671_1_35 p) hq.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 219902325558800) ec8799_5671_1_311 (ec8799_5671_1_1035 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_972 ec8799_5671_1_1068) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_1378 K ec_h0 ec_h1 Q) (nat_lit 0) (ec8799_5671_1_323 ec8799_5671_1_207) (ec8799_5671_1_1054 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1040 K ec_h0 ec_h1 p Q ec8799_5671_1_207 (ec8799_5671_1_1378 K ec_h0 ec_h1 Q) (ec8799_5671_1_925 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1158 K ec_h0 ec_h1 p Q)) (nat_lit 99) ((by decide +kernel)) (ec8799_5671_1_1367 K ec_h0 ec_h1 p Q (ec8799_5671_1_1276 K ec_h0 ec_h1 p Q (ec8799_5671_1_1275 K ec_h0 ec_h1 p Q (ec8799_5671_1_1351 K ec_h0 ec_h1 p Q hq (ec8799_5671_1_1050 K ec_h0 ec_h1 p Q ec8799_5671_1_832 Bool.false (nat_lit 99) (ec8799_5671_1_1281 K ec_h0 ec_h1 p Q (ec8799_5671_1_1388 K ec_h0 ec_h1 p Q h))))))))))) (ec8799_5671_1_1251 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1312 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1330 K ec_h0 ec_h1 p Q (ec8799_5671_1_1387 K ec_h0 ec_h1 p Q ec8799_5671_1_792 ec8799_5671_1_935 Bool.false Bool.false (ec8799_5671_1_1380 K ec_h0 ec_h1 p Q ec8799_5671_1_781 Bool.false (nat_lit 6399) (ec8799_5671_1_1386 K ec_h0 ec_h1 p Q ec8799_5671_1_164 (ec8799_5671_1_98 p) ec8799_5671_1_512 ec8799_5671_1_561 (ec8799_5671_1_1384 K ec_h0 ec_h1 p Q ec8799_5671_1_186 ec8799_5671_1_164 (ec8799_5671_1_710 K ec_h0 ec_h1 Q) (ec8799_5671_1_1140 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1385 K ec_h0 ec_h1 p Q ec8799_5671_1_259 (ec8799_5671_1_98 p) (ec8799_5671_1_1377 K ec_h0 ec_h1 Q) (ec8799_5671_1_1382 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1113 p))) (ec8799_5671_1_1387 K ec_h0 ec_h1 p Q ec8799_5671_1_805 ec8799_5671_1_875 Bool.false Bool.false (ec8799_5671_1_1380 K ec_h0 ec_h1 p Q ec8799_5671_1_797 Bool.false (nat_lit 6399) (ec8799_5671_1_1386 K ec_h0 ec_h1 p Q (ec8799_5671_1_98 p) (ec8799_5671_1_86 p) ec8799_5671_1_562 ec8799_5671_1_575 (ec8799_5671_1_1384 K ec_h0 ec_h1 p Q ec8799_5671_1_259 (ec8799_5671_1_98 p) (ec8799_5671_1_1377 K ec_h0 ec_h1 Q) (ec8799_5671_1_1382 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1383 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1114 p))) (ec8799_5671_1_1380 K ec_h0 ec_h1 p Q ec8799_5671_1_868 Bool.false (nat_lit 6399) (ec8799_5671_1_1386 K ec_h0 ec_h1 p Q (ec8799_5671_1_348 p) (ec8799_5671_1_114 K ec_h0 ec_h1 Q ec8799_5671_1_335) ec8799_5671_1_595 ec8799_5671_1_761 (ec8799_5671_1_1384 K ec_h0 ec_h1 p Q ec8799_5671_1_295 (ec8799_5671_1_348 p) (ec8799_5671_1_918 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1111 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5671_1_982 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1379 K ec_h0 ec_h1 Q) ec8799_5671_1_335 ec8799_5671_1_474 ec8799_5671_1_555 (ec8799_5671_1_1385 K ec_h0 ec_h1 p Q ec8799_5671_1_79 (ec8799_5671_1_1379 K ec_h0 ec_h1 Q) ec8799_5671_1_465 (ec8799_5671_1_1381 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1024 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5671_1_1141 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_74 (ec8799_5671_1_322 p) (ec8799_5671_1_1378 K ec_h0 ec_h1 Q) (ec8799_5671_1_510 K ec_h0 ec_h1 p Q hq) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 109951162781200) ec8799_5671_1_318 (ec8799_5671_1_1036 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_969 ec8799_5671_1_1067) (ec8799_5671_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_5671_1_1378 K ec_h0 ec_h1 Q)) ec8799_5671_1_519 (Nat.mul (nat_lit 2) ec8799_5671_1_492) (ec8799_5671_1_1159 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1056 K ec_h0 ec_h1 p Q (ec8799_5671_1_1378 K ec_h0 ec_h1 Q) ec8799_5671_1_492 (nat_lit 2) (ec8799_5671_1_1043 K ec_h0 ec_h1 p Q ec8799_5671_1_192 (ec8799_5671_1_1378 K ec_h0 ec_h1 Q) (ec8799_5671_1_926 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1157 K ec_h0 ec_h1 p Q))) (nat_lit 49) ((by decide +kernel)) Bool.true (ec8799_5671_1_1366 K ec_h0 ec_h1 p Q (ec8799_5671_1_1277 K ec_h0 ec_h1 p Q (ec8799_5671_1_1274 K ec_h0 ec_h1 p Q (ec8799_5671_1_1352 K ec_h0 ec_h1 p Q hq (ec8799_5671_1_1051 K ec_h0 ec_h1 p Q ec8799_5671_1_834 Bool.false (nat_lit 99) (ec8799_5671_1_1280 K ec_h0 ec_h1 p Q (ec8799_5671_1_1388 K ec_h0 ec_h1 p Q h))))))))))))))) ((by decide +kernel))

private theorem ec8799_5671_1_1390 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → (@LT.lt Real Real.instLT (ec8799_5671_1_618 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q) → False) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec8799_5671_1_646 K ec_h0 ec_h1 p Q) (ec8799_5671_1_618 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1389 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5671_1_1396 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1082 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1397 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) ec8799_5671_1_81 (ec8799_5671_1_885 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1107 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1399 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec8799_5671_1_633 K ec_h0 ec_h1 p Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_647 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1401 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1096 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1403 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1086 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1404 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1001 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1405 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_150 ec8799_5671_1_81) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1106 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1406 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1003 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1407 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_946 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1409 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_944 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1410 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_334 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_983 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1411 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) ec8799_5671_1_12 (ec8799_5671_1_650 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1116 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1412 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_144 (ec8799_5671_1_640 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1156 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1413 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1080 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1415 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_150 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_943 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1416 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_992 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1417 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_5671_1_291 K ec_h0 ec_h1 Q))) (Nat.mul (nat_lit 2) ec8799_5671_1_232) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1124 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1418 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_334 ec8799_5671_1_289) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1129 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1420 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_150 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_942 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1421 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q)) → @LT.lt Real Real.instLT (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1419 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec8799_5671_1_1419 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q) h

private theorem ec8799_5671_1_1422 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_1419 K ec_h0 ec_h1 p Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1419 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1421 K ec_h0 ec_h1 p Q h) (ec8799_5671_1_1399 K ec_h0 ec_h1 p Q)

private theorem ec8799_5671_1_1423 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_1419 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1419 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1399 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1421 K ec_h0 ec_h1 p Q h)

private theorem ec8799_5671_1_1429 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1407 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1431 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) ec8799_5671_1_12 (ec8799_5671_1_650 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1411 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1432 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1401 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1433 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_334 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1410 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1436 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5671_1_150 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1420 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1437 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1416 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1438 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_5671_1_291 K ec_h0 ec_h1 Q))) (Nat.mul (nat_lit 2) ec8799_5671_1_232) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1417 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1439 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1403 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1440 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_150 ec8799_5671_1_81) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1405 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1442 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1409 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1443 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_334 ec8799_5671_1_289) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1418 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1445 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1406 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1446 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1078 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1396 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1447 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5671_1_150 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1415 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1448 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) ec8799_5671_1_144 (ec8799_5671_1_640 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1412 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1449 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1404 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1450 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_934 K ec_h0 ec_h1 p Q) ec8799_5671_1_81 (ec8799_5671_1_885 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1397 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1451 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_1413 K ec_h0 ec_h1 p Q

private theorem ec8799_5671_1_1452 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_1419 K ec_h0 ec_h1 p Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q))) ↦ ec8799_5671_1_1422 K ec_h0 ec_h1 p Q h

private theorem ec8799_5671_1_1453 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_1419 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q))) ↦ ec8799_5671_1_1423 K ec_h0 ec_h1 p Q h

private theorem ec8799_5671_1_1454 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec8799_5671_1_1414 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5671_1_940 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_491 ec8799_5671_1_783) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec8799_5671_1_1414 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q)) ↦ ec8799_5671_1_1429 K ec_h0 ec_h1 p Q ec8799_5671_1_491 ec8799_5671_1_783 Bool.true Bool.true (ec8799_5671_1_1442 K ec_h0 ec_h1 p Q (ec8799_5671_1_1441 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1435 K ec_h0 ec_h1 p Q) ec8799_5671_1_250 ec8799_5671_1_283 (ec8799_5671_1_1436 K ec_h0 ec_h1 p Q ec8799_5671_1_42 (ec8799_5671_1_1441 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1428 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1450 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1440 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1421 K ec_h0 ec_h1 p Q h)) (ec8799_5671_1_1429 K ec_h0 ec_h1 p Q ec8799_5671_1_637 ec8799_5671_1_433 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5671_1_1434 K ec_h0 ec_h1 p Q) ec8799_5671_1_598 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_5671_1_1434 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1435 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5671_1_1430 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1425 K ec_h0 ec_h1 Q)) ec8799_5671_1_280 ec8799_5671_1_368 (ec8799_5671_1_1436 K ec_h0 ec_h1 p Q ec8799_5671_1_81 (ec8799_5671_1_1435 K ec_h0 ec_h1 p Q) (ec8799_5671_1_885 K ec_h0 ec_h1 p Q) (ec8799_5671_1_939 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5671_1_1434 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1430 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1425 K ec_h0 ec_h1 Q) ec8799_5671_1_198 ec8799_5671_1_245 (ec8799_5671_1_1447 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5671_1_1430 K ec_h0 ec_h1 p Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec8799_5671_1_1431 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1447 K ec_h0 ec_h1 p Q ec8799_5671_1_12 (ec8799_5671_1_1425 K ec_h0 ec_h1 Q) (ec8799_5671_1_650 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1115 K ec_h0 ec_h1 p Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec8799_5671_1_1430 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1425 K ec_h0 ec_h1 Q)))) (ec8799_5671_1_1442 K ec_h0 ec_h1 p Q (ec8799_5671_1_1414 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1441 K ec_h0 ec_h1 p Q) ec8799_5671_1_241 ec8799_5671_1_265 (ec8799_5671_1_945 K ec_h0 ec_h1 p Q (ec8799_5671_1_1430 K ec_h0 ec_h1 p Q) ec8799_5671_1_194 (nat_lit 2) (ec8799_5671_1_1436 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5671_1_1430 K ec_h0 ec_h1 p Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec8799_5671_1_1431 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_1447 K ec_h0 ec_h1 p Q ec8799_5671_1_42 (ec8799_5671_1_1441 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1428 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1450 K ec_h0 ec_h1 p Q)) h_1))

private theorem ec8799_5671_1_1455 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (h : Not (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q))) ↦ ec8799_5671_1_1390 K ec_h0 ec_h1 p Q hq fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec8799_5671_1_1414 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1400 K ec_h0 ec_h1 p Q)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1338572) ec8799_5671_1_334 (ec8799_5671_1_961 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_1098 ec8799_5671_1_1101) (ec8799_5671_1_1356 K ec_h0 ec_h1 p Q (ec8799_5671_1_1328 K ec_h0 ec_h1 p Q (ec8799_5671_1_1445 K ec_h0 ec_h1 p Q ec8799_5671_1_807 ec8799_5671_1_929 Bool.false Bool.false (ec8799_5671_1_1437 K ec_h0 ec_h1 p Q ec8799_5671_1_800 Bool.false (nat_lit 6399) (ec8799_5671_1_1449 K ec_h0 ec_h1 p Q (ec8799_5671_1_98 p) (ec8799_5671_1_86 p) ec8799_5671_1_554 ec8799_5671_1_584 (ec8799_5671_1_1433 K ec_h0 ec_h1 p Q ec8799_5671_1_270 (ec8799_5671_1_98 p) (ec8799_5671_1_880 K ec_h0 ec_h1 Q) (ec8799_5671_1_1125 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1443 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1114 p))) (ec8799_5671_1_1445 K ec_h0 ec_h1 p Q ec8799_5671_1_871 ec8799_5671_1_785 Bool.false Bool.false (ec8799_5671_1_1437 K ec_h0 ec_h1 p Q ec8799_5671_1_866 Bool.false (nat_lit 6399) (ec8799_5671_1_1449 K ec_h0 ec_h1 p Q (ec8799_5671_1_348 p) (ec8799_5671_1_114 K ec_h0 ec_h1 Q ec8799_5671_1_343) ec8799_5671_1_600 ec8799_5671_1_751 (ec8799_5671_1_1433 K ec_h0 ec_h1 p Q ec8799_5671_1_297 (ec8799_5671_1_348 p) (ec8799_5671_1_917 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1110 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5671_1_981 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1424 K ec_h0 ec_h1 Q) ec8799_5671_1_343 ec8799_5671_1_473 ec8799_5671_1_534 (ec8799_5671_1_976 K ec_h0 ec_h1 p Q ec8799_5671_1_76 (ec8799_5671_1_1424 K ec_h0 ec_h1 Q) ec8799_5671_1_461 (ec8799_5671_1_1448 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1023 K ec_h0 ec_h1 p Q (nat_lit 2) (ec8799_5671_1_1148 K ec_h0 ec_h1 p Q))) (ec8799_5671_1_418 p (ec8799_5671_1_1427 K ec_h0 ec_h1 Q) (ec8799_5671_1_510 K ec_h0 ec_h1 p Q hq) (ec8799_5671_1_1220 K ec_h0 ec_h1 p Q (ec8799_5671_1_1446 K ec_h0 ec_h1 p Q ec8799_5671_1_1025 ec8799_5671_1_1103 Bool.true Bool.true (ec8799_5671_1_1446 K ec_h0 ec_h1 p Q ec8799_5671_1_847 ec8799_5671_1_956 Bool.true Bool.true (ec8799_5671_1_1446 K ec_h0 ec_h1 p Q ec8799_5671_1_763 ec8799_5671_1_451 Bool.true Bool.true (ec8799_5671_1_1432 K ec_h0 ec_h1 p Q ec8799_5671_1_749 Bool.true (nat_lit 99) (ec8799_5671_1_1210 K ec_h0 ec_h1 p Q (ec8799_5671_1_1452 K ec_h0 ec_h1 p Q h))) (ec8799_5671_1_1432 K ec_h0 ec_h1 p Q ec8799_5671_1_401 Bool.true (nat_lit 27487790694329) (ec8799_5671_1_1097 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_72 (nat_lit 0) ec8799_5671_1_369 (ec8799_5671_1_1095 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1197 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec8799_5671_1_1364 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1334 K ec_h0 ec_h1 p Q (ec8799_5671_1_1360 K ec_h0 ec_h1 p Q hq (ec8799_5671_1_1446 K ec_h0 ec_h1 p Q ec8799_5671_1_883 ec8799_5671_1_794 Bool.false Bool.true (ec8799_5671_1_1432 K ec_h0 ec_h1 p Q ec8799_5671_1_877 Bool.false (nat_lit 99) (ec8799_5671_1_1244 K ec_h0 ec_h1 p Q (ec8799_5671_1_74 (ec8799_5671_1_1435 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1425 K ec_h0 ec_h1 Q) (ec8799_5671_1_1453 K ec_h0 ec_h1 p Q h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_1444 K ec_h0 ec_h1 p Q) ec8799_5671_1_862 (ec8799_5671_1_1435 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1426 K ec_h0 ec_h1 Q) ec8799_5671_1_283 ec8799_5671_1_260 (ec8799_5671_1_1440 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1438 K ec_h0 ec_h1 p Q) (nat_lit 0) ((by decide +kernel)) Bool.true (ec8799_5671_1_1454 K ec_h0 ec_h1 p Q h h_1))))) (ec8799_5671_1_1374 K ec_h0 ec_h1 p Q hq))))))))) (ec8799_5671_1_1437 K ec_h0 ec_h1 p Q ec8799_5671_1_769 Bool.false (nat_lit 6399) (ec8799_5671_1_1449 K ec_h0 ec_h1 p Q (ec8799_5671_1_1424 K ec_h0 ec_h1 Q) (ec8799_5671_1_86 p) ec8799_5671_1_478 ec8799_5671_1_584 (ec8799_5671_1_1433 K ec_h0 ec_h1 p Q ec8799_5671_1_76 (ec8799_5671_1_1424 K ec_h0 ec_h1 Q) ec8799_5671_1_461 (ec8799_5671_1_1448 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1443 K ec_h0 ec_h1 p Q) (ec8799_5671_1_38 (nat_lit 0) (ec8799_5671_1_1427 K ec_h0 ec_h1 Q) (ec8799_5671_1_35 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 164926744170400) ec8799_5671_1_339 (ec8799_5671_1_1039 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5671_1_1026 ec8799_5671_1_1104) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5671_1_1427 K ec_h0 ec_h1 Q) (nat_lit 0) (ec8799_5671_1_356 ec8799_5671_1_141) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_5671_1_1071 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1076 K ec_h0 ec_h1 p Q ec8799_5671_1_141 (ec8799_5671_1_1427 K ec_h0 ec_h1 Q) (ec8799_5671_1_894 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1179 K ec_h0 ec_h1 p Q)) (nat_lit 99) ((by decide +kernel)) (ec8799_5671_1_1439 K ec_h0 ec_h1 p Q ec8799_5671_1_1026 ec8799_5671_1_1104 Bool.true Bool.true (ec8799_5671_1_1439 K ec_h0 ec_h1 p Q ec8799_5671_1_852 ec8799_5671_1_955 Bool.true Bool.true (ec8799_5671_1_1439 K ec_h0 ec_h1 p Q ec8799_5671_1_762 ec8799_5671_1_450 Bool.true Bool.true (ec8799_5671_1_1451 K ec_h0 ec_h1 p Q ec8799_5671_1_744 Bool.true (nat_lit 99) (ec8799_5671_1_1211 K ec_h0 ec_h1 p Q (ec8799_5671_1_1452 K ec_h0 ec_h1 p Q h))) (ec8799_5671_1_1451 K ec_h0 ec_h1 p Q ec8799_5671_1_411 Bool.true (nat_lit 41231686041529) (ec8799_5671_1_1081 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5671_1_72 (nat_lit 0) ec8799_5671_1_362 (ec8799_5671_1_1088 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1198 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec8799_5671_1_1365 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1335 K ec_h0 ec_h1 p Q (ec8799_5671_1_1359 K ec_h0 ec_h1 p Q hq (ec8799_5671_1_1376 K ec_h0 ec_h1 p Q hq (ec8799_5671_1_1451 K ec_h0 ec_h1 p Q ec8799_5671_1_878 Bool.true (nat_lit 99) (ec8799_5671_1_1243 K ec_h0 ec_h1 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec8799_5671_1_1435 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1425 K ec_h0 ec_h1 Q) (ec8799_5671_1_1453 K ec_h0 ec_h1 p Q h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 28) ec8799_5671_1_150 (ec8799_5671_1_1444 K ec_h0 ec_h1 p Q) ec8799_5671_1_862 (ec8799_5671_1_1435 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1426 K ec_h0 ec_h1 Q) ec8799_5671_1_283 ec8799_5671_1_260 (ec8799_5671_1_1440 K ec_h0 ec_h1 p Q) (ec8799_5671_1_1438 K ec_h0 ec_h1 p Q) (nat_lit 0) ((by decide +kernel)) (ec8799_5671_1_1454 K ec_h0 ec_h1 p Q h h_1)))))))))) hq.1))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma low_width_q846_oai (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B)
    {b : 𝓞 K} (hb : b = 0 ∨ b = 1) (x : ZMod Q.q) :
    WidthLE (Q.β p.r * b + Q.repOne x) (height Q p) := by
  have wb : WidthLE b 0 := by
    rcases hb with rfl | rfl
    · exact .zero
    · exact .one
  refine ((Q.width_β p.r).mul wb).add_of_le (Q.width_repOne x) ?_
  exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec8799_5671_1_740 K ec_h0 ec_h1 p Q) (ec8799_5671_1_646 K ec_h0 ec_h1 p Q)) (ec8799_5671_1_1455 K ec_h0 ec_h1 p Q hq)))

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.low_width_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.low_width_q846_oai
