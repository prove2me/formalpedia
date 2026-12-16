-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.pad_width_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:03:07.86948+00:00
-- url     : https://prove2.me/submissions/8994fc0e-ef31-4b80-8775-cf522004af9b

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

private theorem ec8799_5872_1_34 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

private theorem ec8799_5872_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec8799_5872_1_39) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec8799_5872_1_39 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_5872_1_39

private theorem ec8799_5872_1_52 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec8799_5872_1_34 (nat_lit 1)

private theorem ec8799_5872_1_75 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec8799_5872_1_76 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec8799_5872_1_91 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec8799_5872_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5612) ec8799_5872_1_59

private theorem ec8799_5872_1_99 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec8799_5872_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5612) ec8799_5872_1_59

private theorem ec8799_5872_1_101 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec8799_5872_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5612) ec8799_5872_1_59

private theorem ec8799_5872_1_102 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec8799_5872_1_59), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 s ec8799_5872_1_59 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5612) ec8799_5872_1_59

private theorem ec8799_5872_1_107 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec8799_5872_1_59) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5612) ec8799_5872_1_59 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5612) ec8799_5872_1_59

private theorem ec8799_5872_1_129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec8799_5872_1_39) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec8799_5872_1_39 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec8799_5872_1_134 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec8799_5872_1_40 K ec_h0 ec_h1 Q) (ec8799_5872_1_29 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5872_1_40 K ec_h0 ec_h1 Q) (ec8799_5872_1_29 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec8799_5872_1_40 K ec_h0 ec_h1 Q) (ec8799_5872_1_29 K ec_h0 ec_h1 Q)

private theorem ec8799_5872_1_163 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec8799_5872_1_165 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec8799_5872_1_211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_5872_1_31 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5872_1_31 p) ec8799_5872_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5872_1_31 p) ec8799_5872_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_5872_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_5872_1_31 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_5872_1_31 p) → @LE.le Real Real.instLE (ec8799_5872_1_31 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5872_1_31 p) ec8799_5872_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec8799_5872_1_31 p) ec8799_5872_1_30 ((by decide +kernel))).2

private theorem ec8799_5872_1_212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5872_1_31 p) ec8799_5872_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_5872_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_5872_1_31 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_5872_1_211 p).2.1

private theorem ec8799_5872_1_238 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_5872_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec8799_5872_1_78 Bool.false (nat_lit 1000000) (nat_lit 1) ec8799_5872_1_50

private theorem ec8799_5872_1_304 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262

private theorem ec8799_5872_1_307 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262

private theorem ec8799_5872_1_309 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262 ec8799_5872_1_23 ec8799_5872_1_262 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262

private theorem ec8799_5872_1_318 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec8799_5872_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec8799_5872_1_43)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_5872_1_245 ec8799_5872_1_43 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec8799_5872_1_362 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302

private theorem ec8799_5872_1_363 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302

private theorem ec8799_5872_1_364 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302 ec8799_5872_1_66 ec8799_5872_1_302 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302

private theorem ec8799_5872_1_365 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302

private theorem ec8799_5872_1_367 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5872_1_361 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5872_1_361 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5872_1_361

private theorem ec8799_5872_1_371 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_361 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5872_1_361

private theorem ec8799_5872_1_372 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5872_1_361

private theorem ec8799_5872_1_381 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_38 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_383 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_385 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_38 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_343 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_343 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_59 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_91 (ec8799_5872_1_343 p)

private theorem ec8799_5872_1_392 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 ec8799_5872_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 ec8799_5872_1_348) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_59 d) :=
  ec8799_5872_1_91 ec8799_5872_1_348

private theorem ec8799_5872_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_343 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_343 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_59 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_99 (ec8799_5872_1_343 p)

private theorem ec8799_5872_1_394 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 ec8799_5872_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 ec8799_5872_1_348) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_59 d) :=
  ec8799_5872_1_99 ec8799_5872_1_348

private theorem ec8799_5872_1_395 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 ec8799_5872_1_348 ec8799_5872_1_59 ec8799_5872_1_348 :=
  ec8799_5872_1_102 ec8799_5872_1_348

private theorem ec8799_5872_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_343 p) ec8799_5872_1_59 (ec8799_5872_1_343 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_102 (ec8799_5872_1_343 p)

private theorem ec8799_5872_1_400 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 ec8799_5872_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 ec8799_5872_1_348 d t :=
  ec8799_5872_1_101 ec8799_5872_1_348

private theorem ec8799_5872_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_343 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_343 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_101 (ec8799_5872_1_343 p)

private theorem ec8799_5872_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_398 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_398 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5872_1_398 p)

private theorem ec8799_5872_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_398 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5872_1_398 p)

private theorem ec8799_5872_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5872_1_398 p)

private theorem ec8799_5872_1_407 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5872_1_397

private theorem ec8799_5872_1_408 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_397 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5872_1_397

private theorem ec8799_5872_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_366 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_59 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_91 (ec8799_5872_1_366 p)

private theorem ec8799_5872_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_366 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_101 (ec8799_5872_1_366 p)

private theorem ec8799_5872_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_366 p) ec8799_5872_1_59 (ec8799_5872_1_366 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_102 (ec8799_5872_1_366 p)

private theorem ec8799_5872_1_420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_366 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_59 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_99 (ec8799_5872_1_366 p)

private theorem ec8799_5872_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_411 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_411 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5872_1_411 p)

private theorem ec8799_5872_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_411 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_411 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5872_1_411 p)

private theorem ec8799_5872_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_411 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_411 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_411 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5872_1_411 p)

private theorem ec8799_5872_1_428 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380 ec8799_5872_1_113 ec8799_5872_1_380 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380

private theorem ec8799_5872_1_429 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380

private theorem ec8799_5872_1_433 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380

private theorem ec8799_5872_1_434 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380

private theorem ec8799_5872_1_436 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_431 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5872_1_431

private theorem ec8799_5872_1_437 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5872_1_431 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5872_1_431 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5872_1_431 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5872_1_431

private theorem ec8799_5872_1_438 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_431 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5872_1_431 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec8799_5872_1_431

private theorem ec8799_5872_1_440 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5872_1_431 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5872_1_431 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5872_1_431

private theorem ec8799_5872_1_441 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5872_1_431

private theorem ec8799_5872_1_442 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410

private theorem ec8799_5872_1_444 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410

private theorem ec8799_5872_1_445 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410

private theorem ec8799_5872_1_446 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410 ec8799_5872_1_58 ec8799_5872_1_410 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410

private theorem ec8799_5872_1_448 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_443 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec8799_5872_1_443

private theorem ec8799_5872_1_449 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_443 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec8799_5872_1_443 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec8799_5872_1_443

private theorem ec8799_5872_1_451 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec8799_5872_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5872_1_443

private theorem ec8799_5872_1_453 :
    @LE.le Real Real.instLE ec8799_5872_1_43 ec8799_5872_1_245 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec8799_5872_1_245 ec8799_5872_1_43 ec8799_5872_1_318

private theorem ec8799_5872_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_63 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p)

private theorem ec8799_5872_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_63 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p)

private theorem ec8799_5872_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p) ec8799_5872_1_63 (ec8799_5872_1_426 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p)

private theorem ec8799_5872_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10968) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p)

private theorem ec8799_5872_1_463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5872_1_458 p)

private theorem ec8799_5872_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_458 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_458 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5872_1_458 p)

private theorem ec8799_5872_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_458 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_458 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5872_1_458 p)

private theorem ec8799_5872_1_500 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262 ec8799_5872_1_2 ec8799_5872_1_144 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262 ec8799_5872_1_2 ec8799_5872_1_78 ec8799_5872_1_144 ec8799_5872_1_309

private theorem ec8799_5872_1_507 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_508 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_511 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_96 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_512 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_96 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_513 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5872_1_509 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_514 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5872_1_509 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_515 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5872_1_509 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_105 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p)

private theorem ec8799_5872_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_105 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p)

private theorem ec8799_5872_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p)

private theorem ec8799_5872_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p) ec8799_5872_1_105 (ec8799_5872_1_503 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p)

private theorem ec8799_5872_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5872_1_522 p)

private theorem ec8799_5872_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_522 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5872_1_522 p)

private theorem ec8799_5872_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5872_1_522 p)

private theorem ec8799_5872_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_522 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5872_1_522 p)

private theorem ec8799_5872_1_535 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2199023255584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2199023255584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2199023255584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_131 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_538 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2199023255584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2199023255584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2199023255584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_539 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2199023255584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2199023255584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2199023255584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_131 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_540 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_541 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5872_1_537 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_542 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5872_1_537 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_543 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5872_1_537 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_544 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5872_1_537 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_545 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302 ec8799_5872_1_35 ec8799_5872_1_240 :=
  ec8799_5872_1_365 ec8799_5872_1_35 ec8799_5872_1_21 ec8799_5872_1_240 ec8799_5872_1_364

private theorem ec8799_5872_1_550 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) ec8799_5872_1_17 (ec8799_5872_1_120 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) ec8799_5872_1_17 (ec8799_5872_1_250 p) (ec8799_5872_1_120 K ec_h0 ec_h1 Q) (ec8799_5872_1_383 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_551 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 ec8799_5872_1_348 ec8799_5872_1_42 ec8799_5872_1_275 :=
  ec8799_5872_1_400 ec8799_5872_1_42 ec8799_5872_1_20 ec8799_5872_1_275 ec8799_5872_1_395

private theorem ec8799_5872_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_343 p) ec8799_5872_1_42 (ec8799_5872_1_251 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_401 p ec8799_5872_1_42 (ec8799_5872_1_65 p) (ec8799_5872_1_251 p) (ec8799_5872_1_396 p)

private theorem ec8799_5872_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_366 p) ec8799_5872_1_42 ec8799_5872_1_275 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_415 p ec8799_5872_1_42 (ec8799_5872_1_65 p) ec8799_5872_1_275 (ec8799_5872_1_416 p)

private theorem ec8799_5872_1_562 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380 ec8799_5872_1_68 ec8799_5872_1_315 :=
  ec8799_5872_1_433 ec8799_5872_1_68 ec8799_5872_1_21 ec8799_5872_1_315 ec8799_5872_1_428

private theorem ec8799_5872_1_563 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410 ec8799_5872_1_41 ec8799_5872_1_239 :=
  ec8799_5872_1_442 ec8799_5872_1_41 ec8799_5872_1_245 ec8799_5872_1_239 ec8799_5872_1_446

private theorem ec8799_5872_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302 ec8799_5872_1_5 ec8799_5872_1_136 :=
  ec8799_5872_1_365 ec8799_5872_1_5 ec8799_5872_1_19 ec8799_5872_1_136 ec8799_5872_1_545

private theorem ec8799_5872_1_571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p) ec8799_5872_1_26 (ec8799_5872_1_357 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_461 p ec8799_5872_1_26 (ec8799_5872_1_57 p) (ec8799_5872_1_357 p) (ec8799_5872_1_460 p)

private theorem ec8799_5872_1_575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_343 p) ec8799_5872_1_0 ec8799_5872_1_142 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_401 p ec8799_5872_1_0 (ec8799_5872_1_57 p) ec8799_5872_1_142 (ec8799_5872_1_552 p)

private theorem ec8799_5872_1_576 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 ec8799_5872_1_348 ec8799_5872_1_0 ec8799_5872_1_142 :=
  ec8799_5872_1_400 ec8799_5872_1_0 ec8799_5872_1_123 ec8799_5872_1_142 ec8799_5872_1_551

private theorem ec8799_5872_1_578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec8799_5872_1_59 (ec8799_5872_1_366 p) ec8799_5872_1_0 ec8799_5872_1_142 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_415 p ec8799_5872_1_0 ec8799_5872_1_123 ec8799_5872_1_142 (ec8799_5872_1_555 p)

private theorem ec8799_5872_1_582 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410 ec8799_5872_1_1 ec8799_5872_1_158 :=
  ec8799_5872_1_442 ec8799_5872_1_1 ec8799_5872_1_19 ec8799_5872_1_158 ec8799_5872_1_563

private theorem ec8799_5872_1_583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380 ec8799_5872_1_28 ec8799_5872_1_243 :=
  ec8799_5872_1_433 ec8799_5872_1_28 ec8799_5872_1_22 ec8799_5872_1_243 ec8799_5872_1_562

private theorem ec8799_5872_1_588 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_96 ec8799_5872_1_61) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_512 K ec_h0 ec_h1 p Q ec8799_5872_1_61 (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_414 K ec_h0 ec_h1 p Q) (ec8799_5872_1_508 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_589 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_61 (ec8799_5872_1_414 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_507 K ec_h0 ec_h1 p Q ec8799_5872_1_61 (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_414 K ec_h0 ec_h1 p Q) (ec8799_5872_1_508 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_592 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_594 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_254 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_595 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_596 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_254 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_597 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5872_1_593 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_598 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5872_1_593 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_599 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5872_1_593 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_600 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5872_1_593 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_601 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5872_1_593 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_602 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5872_1_593 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p) ec8799_5872_1_70 (ec8799_5872_1_430 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_524 p ec8799_5872_1_70 ec8799_5872_1_245 (ec8799_5872_1_430 p) (ec8799_5872_1_525 p)

private theorem ec8799_5872_1_604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p) ec8799_5872_1_11 (ec8799_5872_1_293 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_461 p ec8799_5872_1_11 ec8799_5872_1_43 (ec8799_5872_1_293 p) (ec8799_5872_1_571 p)

private theorem ec8799_5872_1_607 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_100 (ec8799_5872_1_465 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_538 K ec_h0 ec_h1 p Q ec8799_5872_1_100 (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_465 K ec_h0 ec_h1 p Q) (ec8799_5872_1_540 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_609 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380 ec8799_5872_1_12 ec8799_5872_1_139 :=
  ec8799_5872_1_433 ec8799_5872_1_12 ec8799_5872_1_20 ec8799_5872_1_139 ec8799_5872_1_583

private theorem ec8799_5872_1_610 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_611 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_265 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_613 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_265 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_614 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_615 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5872_1_612 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_616 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5872_1_612 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_617 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5872_1_612 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_618 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5872_1_612 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_619 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5872_1_612 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_620 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5872_1_612 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_621 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5872_1_612 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_623 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_5872_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_113 (nat_lit 1)) :=
  ec8799_5872_1_434 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148)) ec8799_5872_1_609

private theorem ec8799_5872_1_624 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_37 (ec8799_5872_1_241 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_507 K ec_h0 ec_h1 p Q ec8799_5872_1_37 (ec8799_5872_1_250 p) (ec8799_5872_1_241 K ec_h0 ec_h1 Q) (ec8799_5872_1_589 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p) ec8799_5872_1_32 (ec8799_5872_1_359 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_524 p ec8799_5872_1_32 ec8799_5872_1_89 (ec8799_5872_1_359 p) (ec8799_5872_1_603 p)

private theorem ec8799_5872_1_627 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_250 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_131 ec8799_5872_1_67) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_535 K ec_h0 ec_h1 p Q ec8799_5872_1_67 (ec8799_5872_1_250 p) (ec8799_5872_1_330 K ec_h0 ec_h1 Q) (ec8799_5872_1_607 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_628 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_67 (ec8799_5872_1_330 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_538 K ec_h0 ec_h1 p Q ec8799_5872_1_67 (ec8799_5872_1_250 p) (ec8799_5872_1_330 K ec_h0 ec_h1 Q) (ec8799_5872_1_607 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_629 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_10 (ec8799_5872_1_126 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_507 K ec_h0 ec_h1 p Q ec8799_5872_1_10 (ec8799_5872_1_40 K ec_h0 ec_h1 Q) (ec8799_5872_1_126 K ec_h0 ec_h1 Q) (ec8799_5872_1_624 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p)) ec8799_5872_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_105 ec8799_5872_1_18) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_521 p ec8799_5872_1_18 ec8799_5872_1_43 (ec8799_5872_1_289 p) (ec8799_5872_1_625 p)

private theorem ec8799_5872_1_633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p) ec8799_5872_1_18 (ec8799_5872_1_289 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_524 p ec8799_5872_1_18 ec8799_5872_1_43 (ec8799_5872_1_289 p) (ec8799_5872_1_625 p)

private theorem ec8799_5872_1_634 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_33 (ec8799_5872_1_249 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_538 K ec_h0 ec_h1 p Q ec8799_5872_1_33 (ec8799_5872_1_40 K ec_h0 ec_h1 Q) (ec8799_5872_1_249 K ec_h0 ec_h1 Q) (ec8799_5872_1_628 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_636 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_7 ec8799_5872_1_155 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_538 K ec_h0 ec_h1 p Q ec8799_5872_1_7 (ec8799_5872_1_29 K ec_h0 ec_h1 Q) ec8799_5872_1_155 (ec8799_5872_1_634 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_637 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_244 (ec8799_5872_1_579 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_244 ec8799_5872_1_21 (ec8799_5872_1_579 K ec_h0 ec_h1 p Q) (ec8799_5872_1_595 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_638 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5872_1_78 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec8799_5872_1_23 ec8799_5872_1_262 (Nat.add ec8799_5872_1_159 ec8799_5872_1_236) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5872_1_78 (nat_lit 0) (ec8799_5872_1_51 ec8799_5872_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec8799_5872_1_308) (ec8799_5872_1_304 ec8799_5872_1_2 ec8799_5872_1_78 ec8799_5872_1_144 ec8799_5872_1_309) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5872_1_308 ec8799_5872_1_159 ec8799_5872_1_236 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5872_1_308 ec8799_5872_1_104 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_5872_1_308 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5872_1_43 (nat_lit 0) ec8799_5872_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec8799_5872_1_308) (ec8799_5872_1_307 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_5872_1_500) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_5872_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec8799_5872_1_43) ec8799_5872_1_78 ec8799_5872_1_97 ec8799_5872_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_5872_1_308 ec8799_5872_1_43 ec8799_5872_1_74 (nat_lit 1000000) (ec8799_5872_1_304 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_5872_1_500)) (ec8799_5872_1_307 ec8799_5872_1_2 ec8799_5872_1_78 ec8799_5872_1_144 ec8799_5872_1_309) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_5872_1_78 ec8799_5872_1_43 Bool.false (nat_lit 1000000) (nat_lit 0) ec8799_5872_1_50)))

private theorem ec8799_5872_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5872_1_36 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5872_1_78 (ec8799_5872_1_36 p) ec8799_5872_1_638 (ec8799_5872_1_129 p)

private theorem ec8799_5872_1_640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_5872_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_5872_1_36 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec8799_5872_1_78 (ec8799_5872_1_36 p) (ec8799_5872_1_129 p) ec8799_5872_1_638

private theorem ec8799_5872_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_5872_1_36 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_5872_1_31 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_5872_1_36 p) (ec8799_5872_1_31 p) (ec8799_5872_1_76 p) (ec8799_5872_1_639 p)

private theorem ec8799_5872_1_642 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_258 (ec8799_5872_1_590 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_258 ec8799_5872_1_21 (ec8799_5872_1_590 K ec_h0 ec_h1 p Q) (ec8799_5872_1_614 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_5872_1_31 p) ec8799_5872_1_30) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_5872_1_211 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5872_1_36 p) (ec8799_5872_1_31 p) (ec8799_5872_1_639 p) (ec8799_5872_1_76 p))

private theorem ec8799_5872_1_644 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_237 (ec8799_5872_1_573 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_237 ec8799_5872_1_22 (ec8799_5872_1_573 K ec_h0 ec_h1 p Q) (ec8799_5872_1_637 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_645 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_247 (ec8799_5872_1_581 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_247 ec8799_5872_1_22 (ec8799_5872_1_581 K ec_h0 ec_h1 p Q) (ec8799_5872_1_642 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_646 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_214 (ec8799_5872_1_566 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_214 ec8799_5872_1_20 (ec8799_5872_1_566 K ec_h0 ec_h1 p Q) (ec8799_5872_1_644 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_647 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_232 (ec8799_5872_1_577 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_232 ec8799_5872_1_20 (ec8799_5872_1_577 K ec_h0 ec_h1 p Q) (ec8799_5872_1_645 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_648 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_201 (ec8799_5872_1_558 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_201 (ec8799_5872_1_65 p) (ec8799_5872_1_558 K ec_h0 ec_h1 p Q) (ec8799_5872_1_646 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_649 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_222 (ec8799_5872_1_567 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_222 (ec8799_5872_1_228 K ec_h0 ec_h1 Q) (ec8799_5872_1_567 K ec_h0 ec_h1 p Q) (ec8799_5872_1_647 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_650 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_183 (ec8799_5872_1_547 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_183 ec8799_5872_1_123 (ec8799_5872_1_547 K ec_h0 ec_h1 p Q) (ec8799_5872_1_648 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_651 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_140 (ec8799_5872_1_532 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_140 (ec8799_5872_1_71 K ec_h0 ec_h1 Q) (ec8799_5872_1_532 p) (ec8799_5872_1_650 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_652 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_202 (ec8799_5872_1_557 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_202 (ec8799_5872_1_65 p) (ec8799_5872_1_557 K ec_h0 ec_h1 p Q) (ec8799_5872_1_649 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_653 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_119 (ec8799_5872_1_472 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_119 ec8799_5872_1_245 (ec8799_5872_1_472 p) (ec8799_5872_1_651 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_654 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_5872_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_254 ec8799_5872_1_119) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_594 K ec_h0 ec_h1 p Q ec8799_5872_1_119 ec8799_5872_1_245 (ec8799_5872_1_472 p) (ec8799_5872_1_651 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_655 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)) ec8799_5872_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_254 ec8799_5872_1_119) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_119 ec8799_5872_1_245 (ec8799_5872_1_472 p) (ec8799_5872_1_651 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_656 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_167 (ec8799_5872_1_548 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_167 ec8799_5872_1_123 (ec8799_5872_1_548 K ec_h0 ec_h1 p Q) (ec8799_5872_1_652 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_657 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_69 (ec8799_5872_1_425 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_69 ec8799_5872_1_19 (ec8799_5872_1_425 p) (ec8799_5872_1_653 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_658 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)) ec8799_5872_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_265 ec8799_5872_1_138) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_138 ec8799_5872_1_245 (ec8799_5872_1_502 K ec_h0 ec_h1 p Q) (ec8799_5872_1_656 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_659 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_5872_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_265 ec8799_5872_1_138) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_138 ec8799_5872_1_245 (ec8799_5872_1_502 K ec_h0 ec_h1 p Q) (ec8799_5872_1_656 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_660 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_138 (ec8799_5872_1_502 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_138 ec8799_5872_1_245 (ec8799_5872_1_502 K ec_h0 ec_h1 p Q) (ec8799_5872_1_656 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_661 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_27 (ec8799_5872_1_360 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_27 (ec8799_5872_1_57 p) (ec8799_5872_1_360 p) (ec8799_5872_1_657 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_662 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_57 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_254 ec8799_5872_1_27) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_27 (ec8799_5872_1_57 p) (ec8799_5872_1_360 p) (ec8799_5872_1_657 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_663 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) ec8799_5872_1_14 (ec8799_5872_1_295 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_592 K ec_h0 ec_h1 p Q ec8799_5872_1_14 ec8799_5872_1_43 (ec8799_5872_1_295 p) (ec8799_5872_1_661 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_664 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_93 (ec8799_5872_1_470 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_93 (ec8799_5872_1_56 K ec_h0 ec_h1 Q) (ec8799_5872_1_470 p) (ec8799_5872_1_660 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_665 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_73 (ec8799_5872_1_427 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_73 ec8799_5872_1_19 (ec8799_5872_1_427 p) (ec8799_5872_1_664 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_666 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_24 (ec8799_5872_1_358 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_24 (ec8799_5872_1_57 p) (ec8799_5872_1_358 p) (ec8799_5872_1_665 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_667 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_57 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_265 ec8799_5872_1_24) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_24 (ec8799_5872_1_57 p) (ec8799_5872_1_358 p) (ec8799_5872_1_665 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_668 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) ec8799_5872_1_15 (ec8799_5872_1_292 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_610 K ec_h0 ec_h1 p Q ec8799_5872_1_15 ec8799_5872_1_43 (ec8799_5872_1_292 p) (ec8799_5872_1_666 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_669 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) ec8799_5872_1_580 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_452 ec8799_5872_1_580) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q ec8799_5872_1_452 ec8799_5872_1_580 Bool.false Bool.false (ec8799_5872_1_599 K ec_h0 ec_h1 p Q ec8799_5872_1_447 Bool.false (nat_lit 127) (ec8799_5872_1_598 K ec_h0 ec_h1 p Q (ec8799_5872_1_98 p) (ec8799_5872_1_259 p) ec8799_5872_1_305 ec8799_5872_1_269 (ec8799_5872_1_601 K ec_h0 ec_h1 p Q (ec8799_5872_1_57 p) ec8799_5872_1_291 (nat_lit 2) (ec8799_5872_1_594 K ec_h0 ec_h1 p Q ec8799_5872_1_27 (ec8799_5872_1_57 p) (ec8799_5872_1_360 p) (ec8799_5872_1_657 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_596 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5872_1_259 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30128)) (ec8799_5872_1_663 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_212 p)))

private theorem ec8799_5872_1_670 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 2421)) ec8799_5872_1_471) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_471 Bool.false (nat_lit 2421) (ec8799_5872_1_616 K ec_h0 ec_h1 p Q ec8799_5872_1_43 ec8799_5872_1_245 ec8799_5872_1_290 ec8799_5872_1_346 (ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_15 ec8799_5872_1_43 (ec8799_5872_1_292 p) (ec8799_5872_1_666 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_658 K ec_h0 ec_h1 p Q) ec8799_5872_1_318)

private theorem ec8799_5872_1_671 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 2)) ec8799_5872_1_485) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_485 Bool.false (nat_lit 2) (ec8799_5872_1_620 K ec_h0 ec_h1 p Q ec8799_5872_1_257 ec8799_5872_1_55 ec8799_5872_1_355 ec8799_5872_1_342 (ec8799_5872_1_618 K ec_h0 ec_h1 p Q ec8799_5872_1_245 ec8799_5872_1_344 (nat_lit 594) (ec8799_5872_1_659 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_621 K ec_h0 ec_h1 p Q ec8799_5872_1_19 ec8799_5872_1_325 (nat_lit 256) (ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_73 ec8799_5872_1_19 (ec8799_5872_1_427 p) (ec8799_5872_1_664 K ec_h0 ec_h1 p Q))) ec8799_5872_1_165)

private theorem ec8799_5872_1_672 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) ec8799_5872_1_483 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_488 ec8799_5872_1_483) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_488 ec8799_5872_1_483 Bool.false Bool.true (ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_482 Bool.false (nat_lit 127) (ec8799_5872_1_620 K ec_h0 ec_h1 p Q (ec8799_5872_1_65 p) (ec8799_5872_1_57 p) ec8799_5872_1_374 ec8799_5872_1_311 (ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_202 (ec8799_5872_1_65 p) (ec8799_5872_1_557 K ec_h0 ec_h1 p Q) (ec8799_5872_1_649 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_667 K ec_h0 ec_h1 p Q) (ec8799_5872_1_641 p)))

private theorem ec8799_5872_1_673 :
    @LE.le Real Real.instLE ec8799_5872_1_85 ec8799_5872_1_160 :=
  ec8799_5872_1_107 ec8799_5872_1_348 ec8799_5872_1_439 ec8799_5872_1_85 ec8799_5872_1_160 ec8799_5872_1_152 ec8799_5872_1_177 (ec8799_5872_1_408 ec8799_5872_1_43 ec8799_5872_1_92 (nat_lit 1275) (ec8799_5872_1_392 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) ec8799_5872_1_576)) (ec8799_5872_1_407 ec8799_5872_1_123 ec8799_5872_1_147 (nat_lit 64) (ec8799_5872_1_394 ec8799_5872_1_0 ec8799_5872_1_123 ec8799_5872_1_142 ec8799_5872_1_551)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5872_1_397 ec8799_5872_1_279 ec8799_5872_1_287 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec8799_5872_1_397 ec8799_5872_1_85 ec8799_5872_1_48 ec8799_5872_1_132 ec8799_5872_1_204 (ec8799_5872_1_407 ec8799_5872_1_43 ec8799_5872_1_95 (nat_lit 1275) (ec8799_5872_1_394 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) ec8799_5872_1_576)) (ec8799_5872_1_408 ec8799_5872_1_20 ec8799_5872_1_166 (nat_lit 64) (ec8799_5872_1_392 ec8799_5872_1_42 ec8799_5872_1_20 ec8799_5872_1_275 ec8799_5872_1_395)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7148) ec8799_5872_1_113 ec8799_5872_1_380 (Nat.add ec8799_5872_1_301 ec8799_5872_1_510) ec8799_5872_1_85 ec8799_5872_1_48 (Nat.mul (nat_lit 1275) ec8799_5872_1_145) (Nat.mul (nat_lit 64) ec8799_5872_1_191) (ec8799_5872_1_436 ec8799_5872_1_43 ec8799_5872_1_145 (nat_lit 1275) (ec8799_5872_1_429 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148)) ec8799_5872_1_609)) (ec8799_5872_1_441 ec8799_5872_1_20 ec8799_5872_1_191 (nat_lit 64) (ec8799_5872_1_434 ec8799_5872_1_12 ec8799_5872_1_20 ec8799_5872_1_139 ec8799_5872_1_583)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec8799_5872_1_437 ec8799_5872_1_301 ec8799_5872_1_510 Bool.false Bool.false (ec8799_5872_1_440 ec8799_5872_1_277 Bool.false (nat_lit 383) (ec8799_5872_1_438 ec8799_5872_1_43 ec8799_5872_1_22 ec8799_5872_1_149 ec8799_5872_1_196 ec8799_5872_1_623 (ec8799_5872_1_429 ec8799_5872_1_28 ec8799_5872_1_22 ec8799_5872_1_243 ec8799_5872_1_562) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec8799_5872_1_43 ec8799_5872_1_245 ec8799_5872_1_22 ec8799_5872_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec8799_5872_1_22 ec8799_5872_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec8799_5872_1_437 ec8799_5872_1_327 ec8799_5872_1_424 Bool.false Bool.false (ec8799_5872_1_438 ec8799_5872_1_82 ec8799_5872_1_45 ec8799_5872_1_181 ec8799_5872_1_233 (ec8799_5872_1_441 ec8799_5872_1_43 ec8799_5872_1_149 (nat_lit 891) ec8799_5872_1_623) (ec8799_5872_1_436 ec8799_5872_1_21 ec8799_5872_1_221 (nat_lit 64) (ec8799_5872_1_429 ec8799_5872_1_68 ec8799_5872_1_21 ec8799_5872_1_315 ec8799_5872_1_428)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 10712) ec8799_5872_1_66 ec8799_5872_1_302 (Nat.add ec8799_5872_1_284 ec8799_5872_1_300) ec8799_5872_1_82 ec8799_5872_1_45 (Nat.mul (nat_lit 891) ec8799_5872_1_111) (Nat.mul (nat_lit 64) ec8799_5872_1_168) (ec8799_5872_1_371 ec8799_5872_1_43 ec8799_5872_1_111 (nat_lit 891) (ec8799_5872_1_362 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10712)) ec8799_5872_1_565)) (ec8799_5872_1_372 ec8799_5872_1_21 ec8799_5872_1_168 (nat_lit 64) (ec8799_5872_1_363 ec8799_5872_1_35 ec8799_5872_1_21 ec8799_5872_1_240 ec8799_5872_1_364)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5872_1_361 ec8799_5872_1_284 ec8799_5872_1_300 Bool.false Bool.false (ec8799_5872_1_367 ec8799_5872_1_271 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec8799_5872_1_361 ec8799_5872_1_86 ec8799_5872_1_44 ec8799_5872_1_135 ec8799_5872_1_176 (ec8799_5872_1_372 ec8799_5872_1_43 ec8799_5872_1_110 (nat_lit 297) (ec8799_5872_1_363 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10712)) ec8799_5872_1_565)) (ec8799_5872_1_371 ec8799_5872_1_19 ec8799_5872_1_143 (nat_lit 128) (ec8799_5872_1_362 ec8799_5872_1_5 ec8799_5872_1_19 ec8799_5872_1_136 ec8799_5872_1_545)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec8799_5872_1_58 ec8799_5872_1_410 (Nat.add ec8799_5872_1_273 ec8799_5872_1_297) ec8799_5872_1_86 ec8799_5872_1_44 (Nat.mul (nat_lit 297) ec8799_5872_1_106) (Nat.mul (nat_lit 128) ec8799_5872_1_154) (ec8799_5872_1_448 ec8799_5872_1_43 ec8799_5872_1_106 (nat_lit 297) (ec8799_5872_1_445 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec8799_5872_1_582)) (ec8799_5872_1_451 ec8799_5872_1_19 ec8799_5872_1_154 (nat_lit 128) (ec8799_5872_1_444 ec8799_5872_1_1 ec8799_5872_1_19 ec8799_5872_1_158 ec8799_5872_1_563)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_5872_1_443 ec8799_5872_1_273 ec8799_5872_1_297 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5872_1_443 ec8799_5872_1_256 Bool.false (nat_lit 593) (ec8799_5872_1_449 ec8799_5872_1_43 ec8799_5872_1_245 ec8799_5872_1_114 ec8799_5872_1_174 (ec8799_5872_1_444 (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec8799_5872_1_582) (ec8799_5872_1_445 ec8799_5872_1_41 ec8799_5872_1_245 ec8799_5872_1_239 ec8799_5872_1_446) ec8799_5872_1_453)) (ec8799_5872_1_449 ec8799_5872_1_257 ec8799_5872_1_55 ec8799_5872_1_197 ec8799_5872_1_184 (ec8799_5872_1_451 ec8799_5872_1_245 ec8799_5872_1_175 (nat_lit 594) (ec8799_5872_1_444 ec8799_5872_1_41 ec8799_5872_1_245 ec8799_5872_1_239 ec8799_5872_1_446)) (ec8799_5872_1_448 ec8799_5872_1_19 ec8799_5872_1_151 (nat_lit 256) (ec8799_5872_1_445 ec8799_5872_1_1 ec8799_5872_1_19 ec8799_5872_1_158 ec8799_5872_1_563)) ec8799_5872_1_165))))) (ec8799_5872_1_367 ec8799_5872_1_282 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_5872_1_361 ec8799_5872_1_49 ec8799_5872_1_21 ec8799_5872_1_173 ec8799_5872_1_190 (ec8799_5872_1_372 ec8799_5872_1_19 ec8799_5872_1_148 (nat_lit 6) (ec8799_5872_1_363 ec8799_5872_1_5 ec8799_5872_1_19 ec8799_5872_1_136 ec8799_5872_1_545)) (ec8799_5872_1_362 ec8799_5872_1_35 ec8799_5872_1_21 ec8799_5872_1_240 ec8799_5872_1_364) ec8799_5872_1_75))))) (ec8799_5872_1_440 ec8799_5872_1_419 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_5872_1_431 ec8799_5872_1_133 ec8799_5872_1_20 ec8799_5872_1_337 ec8799_5872_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec8799_5872_1_431 ec8799_5872_1_46 ec8799_5872_1_21 ec8799_5872_1_223 ec8799_5872_1_224 (ec8799_5872_1_441 ec8799_5872_1_22 ec8799_5872_1_194 (nat_lit 6) (ec8799_5872_1_434 ec8799_5872_1_28 ec8799_5872_1_22 ec8799_5872_1_243 ec8799_5872_1_562)) (ec8799_5872_1_434 ec8799_5872_1_68 ec8799_5872_1_21 ec8799_5872_1_315 ec8799_5872_1_428)) (ec8799_5872_1_429 ec8799_5872_1_12 ec8799_5872_1_20 ec8799_5872_1_139 ec8799_5872_1_583) ec8799_5872_1_163)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_5872_1_397 ec8799_5872_1_266 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_5872_1_397 ec8799_5872_1_20 ec8799_5872_1_123 ec8799_5872_1_182 ec8799_5872_1_130 (ec8799_5872_1_394 ec8799_5872_1_42 ec8799_5872_1_20 ec8799_5872_1_275 ec8799_5872_1_395) (ec8799_5872_1_392 ec8799_5872_1_0 ec8799_5872_1_123 ec8799_5872_1_142 ec8799_5872_1_551) ec8799_5872_1_238)))

private theorem ec8799_5872_1_674 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) ec8799_5872_1_536 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_491 ec8799_5872_1_536) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_491 ec8799_5872_1_536 Bool.false Bool.true (ec8799_5872_1_671 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_675 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_498 ec8799_5872_1_556) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q ec8799_5872_1_498 ec8799_5872_1_556 Bool.false Bool.false (ec8799_5872_1_599 K ec_h0 ec_h1 p Q ec8799_5872_1_494 Bool.false (nat_lit 127) (ec8799_5872_1_598 K ec_h0 ec_h1 p Q ec8799_5872_1_20 ec8799_5872_1_123 ec8799_5872_1_373 ec8799_5872_1_349 (ec8799_5872_1_594 K ec_h0 ec_h1 p Q ec8799_5872_1_214 ec8799_5872_1_20 (ec8799_5872_1_566 K ec_h0 ec_h1 p Q) (ec8799_5872_1_644 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_183 ec8799_5872_1_123 (ec8799_5872_1_547 K ec_h0 ec_h1 p Q) (ec8799_5872_1_648 K ec_h0 ec_h1 p Q)) ec8799_5872_1_238)) (ec8799_5872_1_599 K ec_h0 ec_h1 p Q ec8799_5872_1_553 Bool.false (nat_lit 127) (ec8799_5872_1_598 K ec_h0 ec_h1 p Q ec8799_5872_1_133 ec8799_5872_1_20 ec8799_5872_1_519 ec8799_5872_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) ec8799_5872_1_46 ec8799_5872_1_21 ec8799_5872_1_388 ec8799_5872_1_390 (ec8799_5872_1_601 K ec_h0 ec_h1 p Q ec8799_5872_1_22 ec8799_5872_1_378 (nat_lit 6) (ec8799_5872_1_594 K ec_h0 ec_h1 p Q ec8799_5872_1_237 ec8799_5872_1_22 (ec8799_5872_1_573 K ec_h0 ec_h1 p Q) (ec8799_5872_1_637 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_594 K ec_h0 ec_h1 p Q ec8799_5872_1_244 ec8799_5872_1_21 (ec8799_5872_1_579 K ec_h0 ec_h1 p Q) (ec8799_5872_1_595 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_214 ec8799_5872_1_20 (ec8799_5872_1_566 K ec_h0 ec_h1 p Q) (ec8799_5872_1_644 K ec_h0 ec_h1 p Q)) ec8799_5872_1_163))

private theorem ec8799_5872_1_676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_411 p) (Nat.add ec8799_5872_1_132 ec8799_5872_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_423 p ec8799_5872_1_85 ec8799_5872_1_160 ec8799_5872_1_132 ec8799_5872_1_186 (ec8799_5872_1_421 p ec8799_5872_1_43 ec8799_5872_1_95 (nat_lit 1275) (ec8799_5872_1_420 p (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec8799_5872_1_578 p))) (ec8799_5872_1_422 p ec8799_5872_1_123 ec8799_5872_1_130 (nat_lit 64) (ec8799_5872_1_412 p ec8799_5872_1_0 ec8799_5872_1_123 ec8799_5872_1_142 (ec8799_5872_1_555 p))) ec8799_5872_1_673

private theorem ec8799_5872_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_411 p) ec8799_5872_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_411 p) (Nat.add ec8799_5872_1_267 ec8799_5872_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5872_1_411 p) ec8799_5872_1_267 ec8799_5872_1_285 Bool.false Bool.false (ec8799_5872_1_676 p)

private theorem ec8799_5872_1_678 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_5872_1_259 p) (ec8799_5872_1_98 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_323 ec8799_5872_1_281) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_616 K ec_h0 ec_h1 p Q (ec8799_5872_1_98 p) (ec8799_5872_1_259 p) ec8799_5872_1_323 ec8799_5872_1_281 (ec8799_5872_1_618 K ec_h0 ec_h1 p Q (ec8799_5872_1_57 p) ec8799_5872_1_306 (nat_lit 2) (ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_24 (ec8799_5872_1_57 p) (ec8799_5872_1_358 p) (ec8799_5872_1_665 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_611 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5872_1_259 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30640)) (ec8799_5872_1_668 K ec_h0 ec_h1 p Q))

private theorem ec8799_5872_1_679 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_323 ec8799_5872_1_281) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_678 K ec_h0 ec_h1 p Q (ec8799_5872_1_212 p)

private theorem ec8799_5872_1_680 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec8799_5872_1_259 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5872_1_71 K ec_h0 ec_h1 Q) ec8799_5872_1_253) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_264 ec8799_5872_1_479) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_597 K ec_h0 ec_h1 p Q (ec8799_5872_1_259 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5872_1_71 K ec_h0 ec_h1 Q) ec8799_5872_1_253) ec8799_5872_1_264 ec8799_5872_1_479 (ec8799_5872_1_594 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5872_1_259 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30128)) (ec8799_5872_1_663 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (ec8799_5872_1_71 K ec_h0 ec_h1 Q) ec8799_5872_1_253 ec8799_5872_1_341 ec8799_5872_1_338 (ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_140 (ec8799_5872_1_71 K ec_h0 ec_h1 Q) (ec8799_5872_1_532 p) (ec8799_5872_1_650 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_600 K ec_h0 ec_h1 p Q ec8799_5872_1_245 ec8799_5872_1_326 (nat_lit 1) (ec8799_5872_1_655 K ec_h0 ec_h1 p Q)))

private theorem ec8799_5872_1_681 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_5872_1_455) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_455 Bool.false (nat_lit 127) (ec8799_5872_1_679 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_682 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE (ec8799_5872_1_228 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5872_1_56 K ec_h0 ec_h1 Q) ec8799_5872_1_253) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_379 ec8799_5872_1_487) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_620 K ec_h0 ec_h1 p Q (ec8799_5872_1_228 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5872_1_56 K ec_h0 ec_h1 Q) ec8799_5872_1_253) ec8799_5872_1_379 ec8799_5872_1_487 (ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_222 (ec8799_5872_1_228 K ec_h0 ec_h1 Q) (ec8799_5872_1_567 K ec_h0 ec_h1 p Q) (ec8799_5872_1_647 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (ec8799_5872_1_56 K ec_h0 ec_h1 Q) ec8799_5872_1_253 ec8799_5872_1_335 ec8799_5872_1_353 (ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_93 (ec8799_5872_1_56 K ec_h0 ec_h1 Q) (ec8799_5872_1_470 p) (ec8799_5872_1_660 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_621 K ec_h0 ec_h1 p Q ec8799_5872_1_245 ec8799_5872_1_346 (nat_lit 1) (ec8799_5872_1_658 K ec_h0 ec_h1 p Q)))

private theorem ec8799_5872_1_683 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_499 ec8799_5872_1_496) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q ec8799_5872_1_499 ec8799_5872_1_496 Bool.false Bool.false (ec8799_5872_1_599 K ec_h0 ec_h1 p Q ec8799_5872_1_493 Bool.false (nat_lit 127) (ec8799_5872_1_598 K ec_h0 ec_h1 p Q ec8799_5872_1_49 ec8799_5872_1_21 ec8799_5872_1_320 ec8799_5872_1_387 (ec8799_5872_1_601 K ec_h0 ec_h1 p Q ec8799_5872_1_19 ec8799_5872_1_303 (nat_lit 6) (ec8799_5872_1_594 K ec_h0 ec_h1 p Q ec8799_5872_1_69 ec8799_5872_1_19 (ec8799_5872_1_425 p) (ec8799_5872_1_653 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_244 ec8799_5872_1_21 (ec8799_5872_1_579 K ec_h0 ec_h1 p Q) (ec8799_5872_1_595 K ec_h0 ec_h1 p Q)) ec8799_5872_1_75)) (ec8799_5872_1_599 K ec_h0 ec_h1 p Q ec8799_5872_1_489 Bool.false (nat_lit 127) (ec8799_5872_1_597 K ec_h0 ec_h1 p Q ec8799_5872_1_123 (ec8799_5872_1_65 p) ec8799_5872_1_345 ec8799_5872_1_356 (ec8799_5872_1_594 K ec_h0 ec_h1 p Q ec8799_5872_1_183 ec8799_5872_1_123 (ec8799_5872_1_547 K ec_h0 ec_h1 p Q) (ec8799_5872_1_648 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_201 (ec8799_5872_1_65 p) (ec8799_5872_1_558 K ec_h0 ec_h1 p Q) (ec8799_5872_1_646 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_640 p)))

private theorem ec8799_5872_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_411 p) (Nat.add ec8799_5872_1_267 ec8799_5872_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_677 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5872_1_411 p) ec8799_5872_1_268 Bool.false (nat_lit 63) (ec8799_5872_1_423 p ec8799_5872_1_123 (ec8799_5872_1_65 p) ec8799_5872_1_147 ec8799_5872_1_166 (ec8799_5872_1_420 p ec8799_5872_1_0 ec8799_5872_1_123 ec8799_5872_1_142 (ec8799_5872_1_555 p)) (ec8799_5872_1_412 p ec8799_5872_1_42 (ec8799_5872_1_65 p) ec8799_5872_1_275 (ec8799_5872_1_416 p)) (ec8799_5872_1_640 p)))

private theorem ec8799_5872_1_685 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) ec8799_5872_1_584 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_462 ec8799_5872_1_584) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_462 ec8799_5872_1_584 Bool.false Bool.false (ec8799_5872_1_681 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_686 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_516 ec8799_5872_1_560) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_516 ec8799_5872_1_560 Bool.false Bool.false (ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_506 Bool.false (nat_lit 127) (ec8799_5872_1_616 K ec_h0 ec_h1 p Q ec8799_5872_1_20 ec8799_5872_1_123 ec8799_5872_1_386 ec8799_5872_1_352 (ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_232 ec8799_5872_1_20 (ec8799_5872_1_577 K ec_h0 ec_h1 p Q) (ec8799_5872_1_645 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_167 ec8799_5872_1_123 (ec8799_5872_1_548 K ec_h0 ec_h1 p Q) (ec8799_5872_1_652 K ec_h0 ec_h1 p Q)) ec8799_5872_1_238)) (ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_559 Bool.false (nat_lit 127) (ec8799_5872_1_616 K ec_h0 ec_h1 p Q ec8799_5872_1_133 ec8799_5872_1_20 ec8799_5872_1_533 ec8799_5872_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) ec8799_5872_1_46 ec8799_5872_1_21 ec8799_5872_1_413 ec8799_5872_1_418 (ec8799_5872_1_618 K ec_h0 ec_h1 p Q ec8799_5872_1_22 ec8799_5872_1_403 (nat_lit 6) (ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_247 ec8799_5872_1_22 (ec8799_5872_1_581 K ec_h0 ec_h1 p Q) (ec8799_5872_1_642 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_258 ec8799_5872_1_21 (ec8799_5872_1_590 K ec_h0 ec_h1 p Q) (ec8799_5872_1_614 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_232 ec8799_5872_1_20 (ec8799_5872_1_577 K ec_h0 ec_h1 p Q) (ec8799_5872_1_645 K ec_h0 ec_h1 p Q)) ec8799_5872_1_163))

private theorem ec8799_5872_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec8799_5872_1_85 (ec8799_5872_1_103 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_107 (ec8799_5872_1_366 p) (Nat.add ec8799_5872_1_267 ec8799_5872_1_285) ec8799_5872_1_85 (ec8799_5872_1_103 p) ec8799_5872_1_152 (Nat.mul (nat_lit 64) ec8799_5872_1_182) (ec8799_5872_1_422 p ec8799_5872_1_43 ec8799_5872_1_92 (nat_lit 1275) (ec8799_5872_1_412 p (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec8799_5872_1_578 p))) (ec8799_5872_1_421 p (ec8799_5872_1_65 p) ec8799_5872_1_182 (nat_lit 64) (ec8799_5872_1_420 p ec8799_5872_1_42 (ec8799_5872_1_65 p) ec8799_5872_1_275 (ec8799_5872_1_416 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec8799_5872_1_684 p)

private theorem ec8799_5872_1_688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_398 p) (Nat.add ec8799_5872_1_132 ec8799_5872_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_402 p ec8799_5872_1_85 (ec8799_5872_1_103 p) ec8799_5872_1_132 ec8799_5872_1_204 (ec8799_5872_1_405 p ec8799_5872_1_43 ec8799_5872_1_95 (nat_lit 1275) (ec8799_5872_1_393 p (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec8799_5872_1_575 p))) (ec8799_5872_1_404 p (ec8799_5872_1_65 p) ec8799_5872_1_166 (nat_lit 64) (ec8799_5872_1_391 p ec8799_5872_1_42 (ec8799_5872_1_65 p) (ec8799_5872_1_251 p) (ec8799_5872_1_396 p))) (ec8799_5872_1_687 p)

private theorem ec8799_5872_1_689 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_319 ec8799_5872_1_466) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q ec8799_5872_1_319 ec8799_5872_1_466 Bool.true Bool.false (ec8799_5872_1_599 K ec_h0 ec_h1 p Q ec8799_5872_1_298 Bool.true (nat_lit 2421) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5872_1_43 (nat_lit 0) ec8799_5872_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5872_1_593 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_14 ec8799_5872_1_43 (ec8799_5872_1_295 p) (ec8799_5872_1_661 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec8799_5872_1_599 K ec_h0 ec_h1 p Q ec8799_5872_1_454 Bool.false (nat_lit 2421) (ec8799_5872_1_598 K ec_h0 ec_h1 p Q ec8799_5872_1_43 ec8799_5872_1_245 ec8799_5872_1_278 ec8799_5872_1_326 (ec8799_5872_1_594 K ec_h0 ec_h1 p Q ec8799_5872_1_14 ec8799_5872_1_43 (ec8799_5872_1_295 p) (ec8799_5872_1_661 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_655 K ec_h0 ec_h1 p Q) ec8799_5872_1_318))

private theorem ec8799_5872_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_398 p) ec8799_5872_1_287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_398 p) (Nat.add ec8799_5872_1_279 ec8799_5872_1_287) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5872_1_398 p) ec8799_5872_1_279 ec8799_5872_1_287 Bool.false Bool.false (ec8799_5872_1_688 p)

private theorem ec8799_5872_1_691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_398 p) (Nat.add ec8799_5872_1_279 ec8799_5872_1_287) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_690 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5872_1_398 p) ec8799_5872_1_266 Bool.false (nat_lit 63) (ec8799_5872_1_402 p (ec8799_5872_1_65 p) (ec8799_5872_1_57 p) ec8799_5872_1_182 ec8799_5872_1_130 (ec8799_5872_1_393 p ec8799_5872_1_42 (ec8799_5872_1_65 p) (ec8799_5872_1_251 p) (ec8799_5872_1_396 p)) (ec8799_5872_1_391 p ec8799_5872_1_0 (ec8799_5872_1_57 p) ec8799_5872_1_142 (ec8799_5872_1_552 p)) (ec8799_5872_1_641 p)))

private theorem ec8799_5872_1_692 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_518 ec8799_5872_1_501) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_518 ec8799_5872_1_501 Bool.false Bool.false (ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_505 Bool.false (nat_lit 127) (ec8799_5872_1_616 K ec_h0 ec_h1 p Q ec8799_5872_1_49 ec8799_5872_1_21 ec8799_5872_1_339 ec8799_5872_1_417 (ec8799_5872_1_618 K ec_h0 ec_h1 p Q ec8799_5872_1_19 ec8799_5872_1_329 (nat_lit 6) (ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_73 ec8799_5872_1_19 (ec8799_5872_1_427 p) (ec8799_5872_1_664 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_258 ec8799_5872_1_21 (ec8799_5872_1_590 K ec_h0 ec_h1 p Q) (ec8799_5872_1_614 K ec_h0 ec_h1 p Q)) ec8799_5872_1_75)) (ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_497 Bool.false (nat_lit 127) (ec8799_5872_1_620 K ec_h0 ec_h1 p Q ec8799_5872_1_123 (ec8799_5872_1_65 p) ec8799_5872_1_350 ec8799_5872_1_369 (ec8799_5872_1_613 K ec_h0 ec_h1 p Q ec8799_5872_1_167 ec8799_5872_1_123 (ec8799_5872_1_548 K ec_h0 ec_h1 p Q) (ec8799_5872_1_652 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_202 (ec8799_5872_1_65 p) (ec8799_5872_1_557 K ec_h0 ec_h1 p Q) (ec8799_5872_1_649 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_640 p)))

private theorem ec8799_5872_1_693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec8799_5872_1_85 (ec8799_5872_1_109 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_107 (ec8799_5872_1_343 p) ec8799_5872_1_439 ec8799_5872_1_85 (ec8799_5872_1_109 p) ec8799_5872_1_152 ec8799_5872_1_177 (ec8799_5872_1_404 p ec8799_5872_1_43 ec8799_5872_1_92 (nat_lit 1275) (ec8799_5872_1_391 p (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec8799_5872_1_575 p))) (ec8799_5872_1_405 p (ec8799_5872_1_57 p) ec8799_5872_1_147 (nat_lit 64) (ec8799_5872_1_393 p ec8799_5872_1_0 (ec8799_5872_1_57 p) ec8799_5872_1_142 (ec8799_5872_1_552 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec8799_5872_1_691 p)

private theorem ec8799_5872_1_694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_458 p) (Nat.add ec8799_5872_1_180 ec8799_5872_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5872_1_458 p) ec8799_5872_1_85 (ec8799_5872_1_109 p) ec8799_5872_1_180 ec8799_5872_1_203 (ec8799_5872_1_463 p ec8799_5872_1_43 ec8799_5872_1_141 (nat_lit 1275) (ec8799_5872_1_456 p ec8799_5872_1_11 ec8799_5872_1_43 (ec8799_5872_1_293 p) (ec8799_5872_1_571 p))) (ec8799_5872_1_464 p (ec8799_5872_1_57 p) ec8799_5872_1_178 (nat_lit 64) (ec8799_5872_1_459 p ec8799_5872_1_26 (ec8799_5872_1_57 p) (ec8799_5872_1_357 p) (ec8799_5872_1_460 p))) (ec8799_5872_1_693 p)

private theorem ec8799_5872_1_695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_458 p) (Nat.mul (Nat.succ (nat_lit 1)) ec8799_5872_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_467 p ec8799_5872_1_294 Bool.false (nat_lit 1) (ec8799_5872_1_694 p)

private theorem ec8799_5872_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_458 p) ec8799_5872_1_286 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_458 p) (Nat.add ec8799_5872_1_317 ec8799_5872_1_286) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5872_1_458 p) ec8799_5872_1_317 ec8799_5872_1_286 Bool.false Bool.false (ec8799_5872_1_695 p)

private theorem ec8799_5872_1_697 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_331 ec8799_5872_1_476) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_331 ec8799_5872_1_476 Bool.true Bool.false (ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_314 Bool.true (nat_lit 2421) (ec8799_5872_1_617 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5872_1_43 (nat_lit 0) ec8799_5872_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5872_1_612 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_15 ec8799_5872_1_43 (ec8799_5872_1_292 p) (ec8799_5872_1_666 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec8799_5872_1_670 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_458 p) (Nat.add ec8799_5872_1_317 ec8799_5872_1_286) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_696 p (ec8799_5872_1_467 p ec8799_5872_1_263 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_5872_1_458 p) (ec8799_5872_1_98 p) (ec8799_5872_1_259 p) ec8799_5872_1_206 ec8799_5872_1_116 (ec8799_5872_1_463 p (ec8799_5872_1_57 p) ec8799_5872_1_179 (nat_lit 2) (ec8799_5872_1_456 p ec8799_5872_1_26 (ec8799_5872_1_57 p) (ec8799_5872_1_357 p) (ec8799_5872_1_460 p))) (ec8799_5872_1_459 p (nat_lit 1) (ec8799_5872_1_259 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10968)) (ec8799_5872_1_604 p)) (ec8799_5872_1_212 p)))

private theorem ec8799_5872_1_699 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_495 ec8799_5872_1_564) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q ec8799_5872_1_495 ec8799_5872_1_564 Bool.false Bool.false (ec8799_5872_1_599 K ec_h0 ec_h1 p Q ec8799_5872_1_490 Bool.false (nat_lit 767) (ec8799_5872_1_598 K ec_h0 ec_h1 p Q ec8799_5872_1_245 ec8799_5872_1_22 ec8799_5872_1_324 ec8799_5872_1_376 (ec8799_5872_1_654 K ec_h0 ec_h1 p Q) (ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_237 ec8799_5872_1_22 (ec8799_5872_1_573 K ec_h0 ec_h1 p Q) (ec8799_5872_1_637 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec8799_5872_1_683 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_700 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) ec8799_5872_1_585 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_587 ec8799_5872_1_585) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q ec8799_5872_1_587 ec8799_5872_1_585 Bool.false Bool.false (ec8799_5872_1_699 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec8799_5872_1_85 (ec8799_5872_1_272 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 10968) ec8799_5872_1_63 (ec8799_5872_1_426 p) (Nat.add ec8799_5872_1_317 ec8799_5872_1_286) ec8799_5872_1_85 (ec8799_5872_1_272 p) (Nat.mul (nat_lit 1275) ec8799_5872_1_156) (Nat.mul (nat_lit 32) ec8799_5872_1_108) (ec8799_5872_1_464 p ec8799_5872_1_43 ec8799_5872_1_156 (nat_lit 1275) (ec8799_5872_1_459 p ec8799_5872_1_11 ec8799_5872_1_43 (ec8799_5872_1_293 p) (ec8799_5872_1_571 p))) (ec8799_5872_1_463 p (ec8799_5872_1_259 p) ec8799_5872_1_108 (nat_lit 32) (ec8799_5872_1_456 p (nat_lit 1) (ec8799_5872_1_259 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10968)) (ec8799_5872_1_604 p))) (nat_lit 1) ((by decide +kernel)) Bool.false (ec8799_5872_1_698 p)

private theorem ec8799_5872_1_702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) (Nat.add ec8799_5872_1_193 ec8799_5872_1_170) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_529 p ec8799_5872_1_85 (ec8799_5872_1_272 p) ec8799_5872_1_193 ec8799_5872_1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_5872_1_522 p) ec8799_5872_1_43 ec8799_5872_1_172 (nat_lit 1275) (ec8799_5872_1_523 p ec8799_5872_1_18 ec8799_5872_1_43 (ec8799_5872_1_289 p) (ec8799_5872_1_625 p))) (ec8799_5872_1_531 p (ec8799_5872_1_259 p) ec8799_5872_1_146 (nat_lit 32) (ec8799_5872_1_521 p (nat_lit 1) (ec8799_5872_1_259 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10348)) (ec8799_5872_1_633 p))) (ec8799_5872_1_701 p)

private theorem ec8799_5872_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) ec8799_5872_1_227 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) (Nat.add ec8799_5872_1_299 ec8799_5872_1_227) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_530 p ec8799_5872_1_299 ec8799_5872_1_227 Bool.false Bool.true (ec8799_5872_1_702 p)

private theorem ec8799_5872_1_704 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_452 ec8799_5872_1_580) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_669 K ec_h0 ec_h1 p Q (ec8799_5872_1_675 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_705 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) (Nat.add ec8799_5872_1_299 ec8799_5872_1_227) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_703 p (ec8799_5872_1_528 p ec8799_5872_1_195 Bool.true (nat_lit 26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5872_1_522 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5872_1_43 (nat_lit 0) ec8799_5872_1_188 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5872_1_522 p)) (ec8799_5872_1_632 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec8799_5872_1_706 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_517 ec8799_5872_1_570) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_517 ec8799_5872_1_570 Bool.false Bool.false (ec8799_5872_1_619 K ec_h0 ec_h1 p Q ec8799_5872_1_504 Bool.false (nat_lit 767) (ec8799_5872_1_616 K ec_h0 ec_h1 p Q ec8799_5872_1_245 ec8799_5872_1_22 ec8799_5872_1_344 ec8799_5872_1_406 (ec8799_5872_1_659 K ec_h0 ec_h1 p Q) (ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_247 ec8799_5872_1_22 (ec8799_5872_1_581 K ec_h0 ec_h1 p Q) (ec8799_5872_1_642 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec8799_5872_1_692 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_707 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_480 ec8799_5872_1_527) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q ec8799_5872_1_480 ec8799_5872_1_527 Bool.false Bool.true (ec8799_5872_1_599 K ec_h0 ec_h1 p Q ec8799_5872_1_475 Bool.false (nat_lit 2) (ec8799_5872_1_597 K ec_h0 ec_h1 p Q ec8799_5872_1_257 ec8799_5872_1_55 ec8799_5872_1_340 ec8799_5872_1_328 (ec8799_5872_1_601 K ec_h0 ec_h1 p Q ec8799_5872_1_245 ec8799_5872_1_324 (nat_lit 594) (ec8799_5872_1_654 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_600 K ec_h0 ec_h1 p Q ec8799_5872_1_19 ec8799_5872_1_310 (nat_lit 256) (ec8799_5872_1_596 K ec_h0 ec_h1 p Q ec8799_5872_1_69 ec8799_5872_1_19 (ec8799_5872_1_425 p) (ec8799_5872_1_653 K ec_h0 ec_h1 p Q))) ec8799_5872_1_165)) (ec8799_5872_1_689 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_708 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) ec8799_5872_1_622 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_591 ec8799_5872_1_622) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_591 ec8799_5872_1_622 Bool.false Bool.true (ec8799_5872_1_706 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_709 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) ec8799_5872_1_605 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_569 ec8799_5872_1_605) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q ec8799_5872_1_569 ec8799_5872_1_605 Bool.true Bool.false (ec8799_5872_1_707 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_522 p) (Nat.add ec8799_5872_1_435 ec8799_5872_1_409) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_5872_1_530 p ec8799_5872_1_435 ec8799_5872_1_409 Bool.false Bool.true (ec8799_5872_1_530 p ec8799_5872_1_242 ec8799_5872_1_332 Bool.false Bool.false (ec8799_5872_1_528 p ec8799_5872_1_225 Bool.false (nat_lit 31) (ec8799_5872_1_529 p ec8799_5872_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5872_1_199 (nat_lit 0) (ec8799_5872_1_523 p ec8799_5872_1_32 ec8799_5872_1_89 (ec8799_5872_1_359 p) (ec8799_5872_1_603 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_5872_1_522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec8799_5872_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec8799_5872_1_528 p ec8799_5872_1_312 Bool.false (nat_lit 1247) (ec8799_5872_1_529 p ec8799_5872_1_245 ec8799_5872_1_43 ec8799_5872_1_220 ec8799_5872_1_188 (ec8799_5872_1_523 p ec8799_5872_1_70 ec8799_5872_1_245 (ec8799_5872_1_430 p) (ec8799_5872_1_525 p)) (ec8799_5872_1_632 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec8799_5872_1_245 ec8799_5872_1_43 ec8799_5872_1_318)))) (ec8799_5872_1_705 p)

private theorem ec8799_5872_1_711 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_462 ec8799_5872_1_584) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_685 K ec_h0 ec_h1 p Q (ec8799_5872_1_686 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec8799_5872_1_316 (ec8799_5872_1_259 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10348) ec8799_5872_1_105 (ec8799_5872_1_503 p) (Nat.add ec8799_5872_1_435 ec8799_5872_1_409) ec8799_5872_1_316 (ec8799_5872_1_259 p) (Nat.add ec8799_5872_1_208 ec8799_5872_1_235) (ec8799_5872_1_128 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5872_1_522 p) ec8799_5872_1_89 ec8799_5872_1_252 ec8799_5872_1_208 ec8799_5872_1_235 (ec8799_5872_1_521 p ec8799_5872_1_32 ec8799_5872_1_89 (ec8799_5872_1_359 p) (ec8799_5872_1_603 p)) (ec8799_5872_1_531 p ec8799_5872_1_245 ec8799_5872_1_219 (nat_lit 39) (ec8799_5872_1_521 p ec8799_5872_1_70 ec8799_5872_1_245 (ec8799_5872_1_430 p) (ec8799_5872_1_525 p)))) (ec8799_5872_1_523 p (nat_lit 1) (ec8799_5872_1_259 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10348)) (ec8799_5872_1_633 p)) (nat_lit 31) ((by decide +kernel)) (ec8799_5872_1_710 p)

private theorem ec8799_5872_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), ec8799_5872_1_255 p ec8799_5872_1_77 → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec8799_5872_1_255 p ec8799_5872_1_77) (ec8799_5872_1_259 p) ec8799_5872_1_316 (ec8799_5872_1_34 (nat_lit 39) (ec8799_5872_1_250 p) ec8799_5872_1_43 (ec8799_5872_1_643 p)) (ec8799_5872_1_712 p)

private theorem ec8799_5872_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT ec8799_5872_1_77 (ec8799_5872_1_250 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_5872_1_250 p) ec8799_5872_1_77 (ec8799_5872_1_713 p)

private theorem ec8799_5872_1_715 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_491 ec8799_5872_1_536) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_674 K ec_h0 ec_h1 p Q (ec8799_5872_1_697 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_716 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) ec8799_5872_1_608 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_572 ec8799_5872_1_608) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_572 ec8799_5872_1_608 Bool.true Bool.false (ec8799_5872_1_715 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_717 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_205 ec8799_5872_1_234) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_542 K ec_h0 ec_h1 p Q ec8799_5872_1_77 (ec8799_5872_1_250 p) ec8799_5872_1_205 ec8799_5872_1_234 (ec8799_5872_1_541 K ec_h0 ec_h1 p Q ec8799_5872_1_43 ec8799_5872_1_171 (nat_lit 549755813888) (ec8799_5872_1_539 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2199023255584)) (ec8799_5872_1_636 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_627 K ec_h0 ec_h1 p Q) (ec8799_5872_1_714 p)

private theorem ec8799_5872_1_718 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) ec8799_5872_1_354 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_333 ec8799_5872_1_354) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_544 K ec_h0 ec_h1 p Q ec8799_5872_1_333 ec8799_5872_1_354 Bool.true Bool.true (ec8799_5872_1_717 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_719 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_569 ec8799_5872_1_605) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_709 K ec_h0 ec_h1 p Q (ec8799_5872_1_704 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_720 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) ec8799_5872_1_631 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_626 ec8799_5872_1_631) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q ec8799_5872_1_626 ec8799_5872_1_631 Bool.true Bool.false (ec8799_5872_1_719 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_721 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_572 ec8799_5872_1_608) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_716 K ec_h0 ec_h1 p Q (ec8799_5872_1_711 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_722 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) ec8799_5872_1_635 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_630 ec8799_5872_1_635) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q ec8799_5872_1_630 ec8799_5872_1_635 Bool.true Bool.true (ec8799_5872_1_721 K ec_h0 ec_h1 p Q)

private theorem ec8799_5872_1_726 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) ec8799_5872_1_17 (ec8799_5872_1_120 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_550 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_727 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_38 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_385 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_728 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_383 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_730 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_599 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_731 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_254 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_594 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_732 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_38 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_381 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_733 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_602 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_734 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_57 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_254 ec8799_5872_1_27) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_662 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_735 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_593 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_597 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_736 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → ec8799_5872_1_255 p (ec8799_5872_1_72 K ec_h0 ec_h1 Q) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (h : ec8799_5872_1_255 p (ec8799_5872_1_72 K ec_h0 ec_h1 Q)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 30128) ec8799_5872_1_254 (ec8799_5872_1_586 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_626 ec8799_5872_1_631) (ec8799_5872_1_720 K ec_h0 ec_h1 p Q (ec8799_5872_1_700 K ec_h0 ec_h1 p Q (ec8799_5872_1_733 K ec_h0 ec_h1 p Q ec8799_5872_1_481 ec8799_5872_1_568 Bool.false Bool.false (ec8799_5872_1_730 K ec_h0 ec_h1 p Q ec8799_5872_1_474 Bool.false (nat_lit 127) (ec8799_5872_1_735 K ec_h0 ec_h1 p Q (ec8799_5872_1_65 p) (ec8799_5872_1_57 p) ec8799_5872_1_351 ec8799_5872_1_288 (ec8799_5872_1_731 K ec_h0 ec_h1 p Q ec8799_5872_1_201 (ec8799_5872_1_65 p) (ec8799_5872_1_558 K ec_h0 ec_h1 p Q) (ec8799_5872_1_646 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_734 K ec_h0 ec_h1 p Q) (ec8799_5872_1_641 p))) (ec8799_5872_1_733 K ec_h0 ec_h1 p Q ec8799_5872_1_473 ec8799_5872_1_534 Bool.false Bool.false (ec8799_5872_1_730 K ec_h0 ec_h1 p Q ec8799_5872_1_468 Bool.false (nat_lit 127) (ec8799_5872_1_735 K ec_h0 ec_h1 p Q (ec8799_5872_1_725 K ec_h0 ec_h1 Q) (ec8799_5872_1_57 p) ec8799_5872_1_336 ec8799_5872_1_288 (ec8799_5872_1_731 K ec_h0 ec_h1 p Q ec8799_5872_1_140 (ec8799_5872_1_725 K ec_h0 ec_h1 Q) (ec8799_5872_1_532 p) (ec8799_5872_1_650 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_734 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_5872_1_723 K ec_h0 ec_h1 Q) (ec8799_5872_1_31 p) hq.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec8799_5872_1_38 (ec8799_5872_1_347 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_153 ec8799_5872_1_231) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5872_1_723 K ec_h0 ec_h1 Q) (nat_lit 0) (ec8799_5872_1_54 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_5872_1_729 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_732 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5872_1_723 K ec_h0 ec_h1 Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_5872_1_726 K ec_h0 ec_h1 p Q)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_5872_1_729 K ec_h0 ec_h1 p Q) ec8799_5872_1_153 ec8799_5872_1_231 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_5872_1_729 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5872_1_250 p) (nat_lit 0) ec8799_5872_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5872_1_729 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_727 K ec_h0 ec_h1 p Q ec8799_5872_1_17 (ec8799_5872_1_250 p) (ec8799_5872_1_724 K ec_h0 ec_h1 Q) (ec8799_5872_1_728 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_643 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_5872_1_729 K ec_h0 ec_h1 p Q) (ec8799_5872_1_250 p) (ec8799_5872_1_72 K ec_h0 ec_h1 Q) ec8799_5872_1_112 ec8799_5872_1_117 (ec8799_5872_1_732 K ec_h0 ec_h1 p Q ec8799_5872_1_17 (ec8799_5872_1_250 p) (ec8799_5872_1_724 K ec_h0 ec_h1 Q) (ec8799_5872_1_728 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_5872_1_729 K ec_h0 ec_h1 p Q) (ec8799_5872_1_723 K ec_h0 ec_h1 Q) ec8799_5872_1_64 (nat_lit 2) (ec8799_5872_1_727 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5872_1_723 K ec_h0 ec_h1 Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_5872_1_726 K ec_h0 ec_h1 p Q))) h)))))) (ec8799_5872_1_730 K ec_h0 ec_h1 p Q ec8799_5872_1_526 Bool.false (nat_lit 127) (ec8799_5872_1_680 K ec_h0 ec_h1 p Q (ec8799_5872_1_52 (ec8799_5872_1_250 p) (ec8799_5872_1_723 K ec_h0 ec_h1 Q) (ec8799_5872_1_643 p) h))))))) ((by decide +kernel))

private theorem ec8799_5872_1_737 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → (@LT.lt Real Real.instLT (ec8799_5872_1_72 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p) → False) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec8799_5872_1_250 p) (ec8799_5872_1_72 K ec_h0 ec_h1 Q) (ec8799_5872_1_736 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_5872_1_745 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec8799_5872_1_40 K ec_h0 ec_h1 Q) (ec8799_5872_1_29 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5872_1_40 K ec_h0 ec_h1 Q) (ec8799_5872_1_29 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_134 K ec_h0 ec_h1 Q

private theorem ec8799_5872_1_749 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_619 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_750 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_515 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_752 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2199023255584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2199023255584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2199023255584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_131 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_539 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_753 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_96 ec8799_5872_1_61) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_588 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_754 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_37 (ec8799_5872_1_241 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_624 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_755 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_10 (ec8799_5872_1_126 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_629 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_756 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_544 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_757 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_615 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_758 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_33 (ec8799_5872_1_249 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_634 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_760 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_540 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_761 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_67 (ec8799_5872_1_330 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_628 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_762 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_542 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_763 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_96 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_511 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_764 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_513 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_766 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_543 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_767 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_96 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_512 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_768 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_265 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_613 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_769 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2199023255584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2199023255584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2199023255584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_131 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_535 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_770 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_61 (ec8799_5872_1_414 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_589 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_771 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_514 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_772 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), Not (@LE.le Real Real.instLE (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p)) → @LT.lt Real Real.instLT (ec8799_5872_1_250 p) (ec8799_5872_1_741 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : Not (@LE.le Real Real.instLE (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec8799_5872_1_741 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p) h

private theorem ec8799_5872_1_778 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec8799_5872_1_40 K ec_h0 ec_h1 Q) (ec8799_5872_1_29 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5872_1_40 K ec_h0 ec_h1 Q) (ec8799_5872_1_29 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_745 K ec_h0 ec_h1 Q

private theorem ec8799_5872_1_784 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_750 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_785 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_37 (ec8799_5872_1_241 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_754 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_786 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_61 (ec8799_5872_1_414 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_770 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_787 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_749 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_788 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_756 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_789 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_33 (ec8799_5872_1_249 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_758 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_791 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_96 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_767 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_792 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) ec8799_5872_1_10 (ec8799_5872_1_126 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_755 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_793 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_764 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_794 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_265 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_768 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_795 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_96 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_763 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_796 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_760 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_797 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2199023255584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2199023255584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2199023255584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_5872_1_131 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_752 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_798 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_766 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_799 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_509 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_771 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_800 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2199023255584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2199023255584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2199023255584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_131 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_769 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_801 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_612 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_757 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_802 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_5872_1_537 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_762 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_803 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) ec8799_5872_1_67 (ec8799_5872_1_330 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_761 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_804 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_5872_1_96 ec8799_5872_1_61) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5872_1_753 K ec_h0 ec_h1 p Q

private theorem ec8799_5872_1_807 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), Not (@LE.le Real Real.instLE (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p)) → @LT.lt Real Real.instLT (ec8799_5872_1_250 p) (ec8799_5872_1_741 K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : Not (@LE.le Real Real.instLE (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p))) ↦ ec8799_5872_1_772 K ec_h0 ec_h1 p Q h

private theorem ec8799_5872_1_808 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → Not (@LE.le Real Real.instLE (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (h : Not (@LE.le Real Real.instLE (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p))) ↦ ec8799_5872_1_737 K ec_h0 ec_h1 p Q hq fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec8799_5872_1_747 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 30640) ec8799_5872_1_265 (ec8799_5872_1_606 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_630 ec8799_5872_1_635) (ec8799_5872_1_722 K ec_h0 ec_h1 p Q (ec8799_5872_1_708 K ec_h0 ec_h1 p Q (ec8799_5872_1_801 K ec_h0 ec_h1 p Q ec8799_5872_1_561 ec8799_5872_1_574 Bool.true Bool.false (ec8799_5872_1_672 K ec_h0 ec_h1 p Q (ec8799_5872_1_787 K ec_h0 ec_h1 p Q ec8799_5872_1_478 Bool.true (nat_lit 127) (ec8799_5872_1_617 K ec_h0 ec_h1 p Q (ec8799_5872_1_259 p) (ec8799_5872_1_774 K ec_h0 ec_h1 Q) ec8799_5872_1_280 ec8799_5872_1_377 (ec8799_5872_1_794 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5872_1_259 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30640)) (ec8799_5872_1_668 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_611 K ec_h0 ec_h1 p Q ec8799_5872_1_222 (ec8799_5872_1_774 K ec_h0 ec_h1 Q) (ec8799_5872_1_567 K ec_h0 ec_h1 p Q) (ec8799_5872_1_647 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec8799_5872_1_250 p) (ec8799_5872_1_777 K ec_h0 ec_h1 Q) (ec8799_5872_1_807 K ec_h0 ec_h1 p Q h) (ec8799_5872_1_643 p))))) (ec8799_5872_1_801 K ec_h0 ec_h1 p Q ec8799_5872_1_549 ec8799_5872_1_477 Bool.false Bool.false (ec8799_5872_1_787 K ec_h0 ec_h1 p Q ec8799_5872_1_546 Bool.false (nat_lit 127) (ec8799_5872_1_682 K ec_h0 ec_h1 p Q (ec8799_5872_1_52 (ec8799_5872_1_777 K ec_h0 ec_h1 Q) (ec8799_5872_1_782 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5872_1_250 p) (ec8799_5872_1_777 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec8799_5872_1_31 p) ec8799_5872_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (ec8799_5872_1_807 K ec_h0 ec_h1 p Q h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec8799_5872_1_96 (ec8799_5872_1_486 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_321 ec8799_5872_1_492) (ec8799_5872_1_777 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_5872_1_782 K ec_h0 ec_h1 Q)) ec8799_5872_1_213 (Nat.mul (nat_lit 2) ec8799_5872_1_157) (ec8799_5872_1_804 K ec_h0 ec_h1 p Q) (ec8799_5872_1_784 K ec_h0 ec_h1 p Q (ec8799_5872_1_782 K ec_h0 ec_h1 Q) ec8799_5872_1_157 (nat_lit 2) (ec8799_5872_1_795 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5872_1_782 K ec_h0 ec_h1 Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec8799_5872_1_792 K ec_h0 ec_h1 p Q))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec8799_5872_1_799 K ec_h0 ec_h1 p Q ec8799_5872_1_321 ec8799_5872_1_492 Bool.true Bool.true (ec8799_5872_1_793 K ec_h0 ec_h1 p Q (ec8799_5872_1_250 p) (ec8799_5872_1_777 K ec_h0 ec_h1 Q) ec8799_5872_1_209 ec8799_5872_1_213 (ec8799_5872_1_795 K ec_h0 ec_h1 p Q ec8799_5872_1_37 (ec8799_5872_1_250 p) (ec8799_5872_1_780 K ec_h0 ec_h1 Q) (ec8799_5872_1_786 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_804 K ec_h0 ec_h1 p Q) (ec8799_5872_1_807 K ec_h0 ec_h1 p Q h)) (ec8799_5872_1_799 K ec_h0 ec_h1 p Q ec8799_5872_1_399 ec8799_5872_1_313 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_5872_1_805 K ec_h0 ec_h1 p Q) ec8799_5872_1_375 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_5872_1_805 K ec_h0 ec_h1 p Q) (ec8799_5872_1_777 K ec_h0 ec_h1 Q) (ec8799_5872_1_776 K ec_h0 ec_h1 Q) ec8799_5872_1_215 ec8799_5872_1_270 (ec8799_5872_1_795 K ec_h0 ec_h1 p Q ec8799_5872_1_61 (ec8799_5872_1_777 K ec_h0 ec_h1 Q) (ec8799_5872_1_414 K ec_h0 ec_h1 p Q) (ec8799_5872_1_508 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5872_1_805 K ec_h0 ec_h1 p Q) (ec8799_5872_1_775 K ec_h0 ec_h1 Q) (ec8799_5872_1_782 K ec_h0 ec_h1 Q) ec8799_5872_1_189 ec8799_5872_1_137 (ec8799_5872_1_791 K ec_h0 ec_h1 p Q ec8799_5872_1_10 (ec8799_5872_1_775 K ec_h0 ec_h1 Q) (ec8799_5872_1_783 K ec_h0 ec_h1 Q) (ec8799_5872_1_785 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_791 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_5872_1_782 K ec_h0 ec_h1 Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec8799_5872_1_792 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_778 K ec_h0 ec_h1 Q))) (ec8799_5872_1_793 K ec_h0 ec_h1 p Q (ec8799_5872_1_773 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p) ec8799_5872_1_200 ec8799_5872_1_210 (ec8799_5872_1_784 K ec_h0 ec_h1 p Q (ec8799_5872_1_775 K ec_h0 ec_h1 Q) ec8799_5872_1_169 (nat_lit 2) (ec8799_5872_1_795 K ec_h0 ec_h1 p Q ec8799_5872_1_10 (ec8799_5872_1_775 K ec_h0 ec_h1 Q) (ec8799_5872_1_783 K ec_h0 ec_h1 Q) (ec8799_5872_1_785 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_791 K ec_h0 ec_h1 p Q ec8799_5872_1_37 (ec8799_5872_1_250 p) (ec8799_5872_1_780 K ec_h0 ec_h1 Q) (ec8799_5872_1_786 K ec_h0 ec_h1 p Q)) h_1))))))) (ec8799_5872_1_787 K ec_h0 ec_h1 p Q ec8799_5872_1_469 Bool.false (nat_lit 127) (ec8799_5872_1_620 K ec_h0 ec_h1 p Q (ec8799_5872_1_779 K ec_h0 ec_h1 Q) (ec8799_5872_1_57 p) ec8799_5872_1_334 ec8799_5872_1_311 (ec8799_5872_1_794 K ec_h0 ec_h1 p Q ec8799_5872_1_93 (ec8799_5872_1_779 K ec_h0 ec_h1 Q) (ec8799_5872_1_470 p) (ec8799_5872_1_660 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_667 K ec_h0 ec_h1 p Q) (ec8799_5872_1_34 (nat_lit 0) (ec8799_5872_1_782 K ec_h0 ec_h1 Q) (ec8799_5872_1_31 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2199023255584) ec8799_5872_1_131 (ec8799_5872_1_520 K ec_h0 ec_h1 p Q) (Nat.add ec8799_5872_1_457 ec8799_5872_1_554) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_5872_1_782 K ec_h0 ec_h1 Q) (nat_lit 0) (ec8799_5872_1_161 ec8799_5872_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_5872_1_806 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_797 K ec_h0 ec_h1 p Q ec8799_5872_1_7 (ec8799_5872_1_782 K ec_h0 ec_h1 Q) ec8799_5872_1_155 (ec8799_5872_1_789 K ec_h0 ec_h1 p Q)) (nat_lit 1) ((by decide +kernel)) (ec8799_5872_1_788 K ec_h0 ec_h1 p Q ec8799_5872_1_457 ec8799_5872_1_554 Bool.true Bool.true (ec8799_5872_1_788 K ec_h0 ec_h1 p Q ec8799_5872_1_384 ec8799_5872_1_226 Bool.true Bool.true (ec8799_5872_1_798 K ec_h0 ec_h1 p Q ec8799_5872_1_370 Bool.true (nat_lit 1) (ec8799_5872_1_802 K ec_h0 ec_h1 p Q (ec8799_5872_1_250 p) (ec8799_5872_1_777 K ec_h0 ec_h1 Q) ec8799_5872_1_229 ec8799_5872_1_246 (ec8799_5872_1_797 K ec_h0 ec_h1 p Q ec8799_5872_1_67 (ec8799_5872_1_250 p) (ec8799_5872_1_330 K ec_h0 ec_h1 Q) (ec8799_5872_1_607 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_800 K ec_h0 ec_h1 p Q ec8799_5872_1_100 (ec8799_5872_1_777 K ec_h0 ec_h1 Q) (ec8799_5872_1_790 K ec_h0 ec_h1 p Q) (ec8799_5872_1_796 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_807 K ec_h0 ec_h1 p Q h))) (ec8799_5872_1_798 K ec_h0 ec_h1 p Q ec8799_5872_1_198 Bool.true (nat_lit 549755813887) (ec8799_5872_1_802 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_5872_1_43 (nat_lit 0) ec8799_5872_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_5872_1_806 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_800 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_5872_1_43 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2199023255584)) (ec8799_5872_1_636 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec8799_5872_1_788 K ec_h0 ec_h1 p Q ec8799_5872_1_450 ec8799_5872_1_484 Bool.false Bool.true (ec8799_5872_1_798 K ec_h0 ec_h1 p Q ec8799_5872_1_432 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_5872_1_806 K ec_h0 ec_h1 p Q) (ec8799_5872_1_777 K ec_h0 ec_h1 Q) (ec8799_5872_1_776 K ec_h0 ec_h1 Q) ec8799_5872_1_248 ec8799_5872_1_322 (ec8799_5872_1_797 K ec_h0 ec_h1 p Q ec8799_5872_1_100 (ec8799_5872_1_777 K ec_h0 ec_h1 Q) (ec8799_5872_1_790 K ec_h0 ec_h1 p Q) (ec8799_5872_1_796 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_5872_1_806 K ec_h0 ec_h1 p Q) (ec8799_5872_1_775 K ec_h0 ec_h1 Q) (ec8799_5872_1_782 K ec_h0 ec_h1 Q) ec8799_5872_1_216 ec8799_5872_1_207 (ec8799_5872_1_800 K ec_h0 ec_h1 p Q ec8799_5872_1_33 (ec8799_5872_1_775 K ec_h0 ec_h1 Q) (ec8799_5872_1_781 K ec_h0 ec_h1 Q) (ec8799_5872_1_803 K ec_h0 ec_h1 p Q)) (ec8799_5872_1_800 K ec_h0 ec_h1 p Q ec8799_5872_1_7 (ec8799_5872_1_782 K ec_h0 ec_h1 Q) ec8799_5872_1_155 (ec8799_5872_1_789 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_778 K ec_h0 ec_h1 Q))) (ec8799_5872_1_718 K ec_h0 ec_h1 p Q (ec8799_5872_1_802 K ec_h0 ec_h1 p Q (ec8799_5872_1_773 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p) ec8799_5872_1_230 ec8799_5872_1_234 (ec8799_5872_1_541 K ec_h0 ec_h1 p Q (ec8799_5872_1_775 K ec_h0 ec_h1 Q) ec8799_5872_1_218 (nat_lit 2) (ec8799_5872_1_797 K ec_h0 ec_h1 p Q ec8799_5872_1_33 (ec8799_5872_1_775 K ec_h0 ec_h1 Q) (ec8799_5872_1_781 K ec_h0 ec_h1 Q) (ec8799_5872_1_803 K ec_h0 ec_h1 p Q))) (ec8799_5872_1_627 K ec_h0 ec_h1 p Q) h_1))))) hq.1))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma pad_width_q846_oai (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) (x : ZMod Q.q) :
    WidthLE (Q.repOne x) ((p.B : ℝ) ^ 2) :=
  (Q.width_repOne x).mono (by 
                                exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec8799_5872_1_217 K ec_h0 ec_h1 Q) (ec8799_5872_1_250 p)) (ec8799_5872_1_808 K ec_h0 ec_h1 p Q hq))))

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.pad_width_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.pad_width_q846_oai
