-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.inv_freq_le_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:40:11.123485+00:00
-- url     : https://prove2.me/submissions/b0b19363-4138-4cb2-b421-7a1a58e85fe7

import Lean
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
import Definitions.hex_0d.hex_d3.Def_OAIQ846ER010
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Chunks
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frequency bands for the high-digit low signals

One low signal per clock bit and per chunk. The dilation `l` in the tag test
selects a chunk; for that chunk, the scale condition on
the horizontal frequency forces `l * s` inside our low band, as in (a:band) of
the ERH paper. We use ratio 16 instead of 2 for the chunks.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

variable (p : Params)

private theorem ec45655_1316_1_24 :
    ∀ (i n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_1316_1_14 i) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_1316_1_14 i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec45655_1316_1_14 i)

private theorem ec45655_1316_1_25 :
    ∀ (i : Nat), @Eq Real (ec45655_1316_1_14 i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_1316_1_14 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_1316_1_14 i)

private theorem ec45655_1316_1_43 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B_lower p)

private theorem ec45655_1316_1_47 :
    ∀ (u l : Real), And (@LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false l) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false l) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u))))))) :=
  fun (u l : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false l u).2.2.2.2.2.2

private theorem ec45655_1316_1_70 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec45655_1316_1_21) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec45655_1316_1_21 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q_lower p)

private theorem ec45655_1316_1_113 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec45655_1316_1_108 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec45655_1316_1_108))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec45655_1316_1_108 → @LE.le Real Real.instLE ec45655_1316_1_108 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast i) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec45655_1316_1_108 i).2

private theorem ec45655_1316_1_118 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec45655_1316_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec45655_1316_1_35)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_1316_1_51 ec45655_1316_1_35 Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec45655_1316_1_21)

private theorem ec45655_1316_1_140 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119

private theorem ec45655_1316_1_144 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 ec45655_1316_1_26 ec45655_1316_1_119 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119

private theorem ec45655_1316_1_145 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119

private theorem ec45655_1316_1_164 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146

private theorem ec45655_1316_1_165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146

private theorem ec45655_1316_1_166 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 ec45655_1316_1_44 ec45655_1316_1_146 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146

private theorem ec45655_1316_1_167 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146

private theorem ec45655_1316_1_169 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_168 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec45655_1316_1_168

private theorem ec45655_1316_1_170 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_168

private theorem ec45655_1316_1_173 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec45655_1316_1_168 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec45655_1316_1_168 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_168

private theorem ec45655_1316_1_175 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156

private theorem ec45655_1316_1_176 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156

private theorem ec45655_1316_1_177 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 ec45655_1316_1_28 ec45655_1316_1_156 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156

private theorem ec45655_1316_1_190 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184

private theorem ec45655_1316_1_191 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184

private theorem ec45655_1316_1_192 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 ec45655_1316_1_41 ec45655_1316_1_185 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185

private theorem ec45655_1316_1_195 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185

private theorem ec45655_1316_1_196 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184

private theorem ec45655_1316_1_197 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 ec45655_1316_1_39 ec45655_1316_1_184 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184

private theorem ec45655_1316_1_198 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185

private theorem ec45655_1316_1_199 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185

private theorem ec45655_1316_1_200 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_194

private theorem ec45655_1316_1_201 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_193

private theorem ec45655_1316_1_202 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_194 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec45655_1316_1_194

private theorem ec45655_1316_1_203 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_193 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec45655_1316_1_193

private theorem ec45655_1316_1_216 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 ec45655_1316_1_5 ec45655_1316_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 ec45655_1316_1_5 ec45655_1316_1_51 ec45655_1316_1_85 ec45655_1316_1_144

private theorem ec45655_1316_1_229 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 ec45655_1316_1_23 ec45655_1316_1_109 :=
  ec45655_1316_1_167 ec45655_1316_1_23 ec45655_1316_1_13 ec45655_1316_1_109 ec45655_1316_1_166

private theorem ec45655_1316_1_231 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 ec45655_1316_1_2 ec45655_1316_1_117 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 ec45655_1316_1_2 ec45655_1316_1_35 ec45655_1316_1_117 ec45655_1316_1_177

private theorem ec45655_1316_1_236 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 ec45655_1316_1_20 ec45655_1316_1_159 :=
  ec45655_1316_1_198 ec45655_1316_1_20 ec45655_1316_1_13 ec45655_1316_1_159 ec45655_1316_1_192

private theorem ec45655_1316_1_237 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 ec45655_1316_1_19 ec45655_1316_1_160 :=
  ec45655_1316_1_196 ec45655_1316_1_19 ec45655_1316_1_16 ec45655_1316_1_160 ec45655_1316_1_197

private theorem ec45655_1316_1_240 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 ec45655_1316_1_4 ec45655_1316_1_71 :=
  ec45655_1316_1_167 ec45655_1316_1_4 ec45655_1316_1_16 ec45655_1316_1_71 ec45655_1316_1_229

private theorem ec45655_1316_1_248 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 ec45655_1316_1_6 ec45655_1316_1_83 :=
  ec45655_1316_1_196 ec45655_1316_1_6 ec45655_1316_1_112 ec45655_1316_1_83 ec45655_1316_1_237

private theorem ec45655_1316_1_249 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 ec45655_1316_1_12 ec45655_1316_1_74 :=
  ec45655_1316_1_198 ec45655_1316_1_12 ec45655_1316_1_111 ec45655_1316_1_74 ec45655_1316_1_236

private theorem ec45655_1316_1_254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_124 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)

private theorem ec45655_1316_1_255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)

private theorem ec45655_1316_1_257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)

private theorem ec45655_1316_1_258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_124 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)

private theorem ec45655_1316_1_259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_116 (ec45655_1316_1_252 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_116 (ec45655_1316_1_14 i) (ec45655_1316_1_252 p u l i) (ec45655_1316_1_255 p u l i)

private theorem ec45655_1316_1_270 :
    ∀ (i : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i) :=
  fun (i : Nat) ↦ (ec45655_1316_1_113 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 (Nat.add ec45655_1316_1_98 ec45655_1316_1_106) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_108 (nat_lit 0) (ec45655_1316_1_37 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec45655_1316_1_174) (ec45655_1316_1_175 (nat_lit 1) ec45655_1316_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec45655_1316_1_231) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_174 ec45655_1316_1_98 ec45655_1316_1_106 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_174 ec45655_1316_1_78 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_174 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_35 (nat_lit 0) ec45655_1316_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec45655_1316_1_174) (ec45655_1316_1_176 ec45655_1316_1_2 ec45655_1316_1_35 ec45655_1316_1_117 ec45655_1316_1_177) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) ec45655_1316_1_35) ec45655_1316_1_108 ec45655_1316_1_72 ec45655_1316_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_174 ec45655_1316_1_35 ec45655_1316_1_66 (nat_lit 16) (ec45655_1316_1_175 ec45655_1316_1_2 ec45655_1316_1_35 ec45655_1316_1_117 ec45655_1316_1_177)) (ec45655_1316_1_176 (nat_lit 1) ec45655_1316_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec45655_1316_1_231) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_1316_1_108 ec45655_1316_1_35 Bool.false (nat_lit 16) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))

private theorem ec45655_1316_1_271 :
    ∀ (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_1316_1_114 u l) :=
  fun (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_1316_1_152 i) (ec45655_1316_1_114 u l) (ec45655_1316_1_270 i) hi

private theorem ec45655_1316_1_272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) (ec45655_1316_1_17 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_124 ec45655_1316_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_258 p u l i ec45655_1316_1_110 (ec45655_1316_1_17 p) (ec45655_1316_1_250 p u l i) (ec45655_1316_1_269 p u l i)

private theorem ec45655_1316_1_273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_110 (ec45655_1316_1_250 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_110 (ec45655_1316_1_17 p) (ec45655_1316_1_250 p u l i) (ec45655_1316_1_269 p u l i)

private theorem ec45655_1316_1_274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_107 (ec45655_1316_1_246 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_107 (ec45655_1316_1_27 p) (ec45655_1316_1_246 p u l i) (ec45655_1316_1_273 p u l i)

private theorem ec45655_1316_1_275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_104 (ec45655_1316_1_244 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_104 ec45655_1316_1_51 (ec45655_1316_1_244 p u l i) (ec45655_1316_1_274 p u l i)

private theorem ec45655_1316_1_276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_99 (ec45655_1316_1_243 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_99 (ec45655_1316_1_45 p) (ec45655_1316_1_243 p u l i) (ec45655_1316_1_275 p u l i)

private theorem ec45655_1316_1_277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_90 (ec45655_1316_1_235 u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_90 (ec45655_1316_1_49 p) (ec45655_1316_1_235 u l i) (ec45655_1316_1_276 p u l i)

private theorem ec45655_1316_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) (ec45655_1316_1_3 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_124 ec45655_1316_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_258 p u l i ec45655_1316_1_76 (ec45655_1316_1_3 u) (ec45655_1316_1_234 u l i) (ec45655_1316_1_277 p u l i)

private theorem ec45655_1316_1_279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_76 (ec45655_1316_1_234 u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_76 (ec45655_1316_1_3 u) (ec45655_1316_1_234 u l i) (ec45655_1316_1_277 p u l i)

private theorem ec45655_1316_1_280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_59 (ec45655_1316_1_232 u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_59 (ec45655_1316_1_11 l) (ec45655_1316_1_232 u l i) (ec45655_1316_1_279 p u l i)

private theorem ec45655_1316_1_281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_40 (ec45655_1316_1_222 i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_40 (ec45655_1316_1_120 u l) (ec45655_1316_1_222 i) (ec45655_1316_1_280 p u l i)

private theorem ec45655_1316_1_282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_18 (ec45655_1316_1_189 i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_18 (ec45655_1316_1_148 i) (ec45655_1316_1_189 i) (ec45655_1316_1_281 p u l i)

private theorem ec45655_1316_1_283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_7 ec45655_1316_1_88 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_7 (ec45655_1316_1_157 i) ec45655_1316_1_88 (ec45655_1316_1_282 p u l i)

private theorem ec45655_1316_1_284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_137 ec45655_1316_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_266 p u l i ec45655_1316_1_48 ec45655_1316_1_51 ec45655_1316_1_137 ec45655_1316_1_179 (ec45655_1316_1_262 p u l i ec45655_1316_1_35 ec45655_1316_1_127 (nat_lit 1000000) (ec45655_1316_1_254 p u l i (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76001704)) (ec45655_1316_1_283 p u l i))) (ec45655_1316_1_258 p u l i ec45655_1316_1_104 ec45655_1316_1_51 (ec45655_1316_1_244 p u l i) (ec45655_1316_1_274 p u l i)) ec45655_1316_1_118

private theorem ec45655_1316_1_285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 18)) ec45655_1316_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_210 Bool.false (nat_lit 18) (ec45655_1316_1_284 p u l i)

private theorem ec45655_1316_1_286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (l : Real), @LE.le Real Real.instLE l u → ∀ (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_155 ec45655_1316_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (l : Real) (hl' : @LE.le Real Real.instLE l u) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_265 p u l i (ec45655_1316_1_11 l) (ec45655_1316_1_3 u) ec45655_1316_1_155 ec45655_1316_1_158 (ec45655_1316_1_254 p u l i ec45655_1316_1_59 (ec45655_1316_1_11 l) (ec45655_1316_1_232 u l i) (ec45655_1316_1_279 p u l i)) (ec45655_1316_1_278 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false l u hl' (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe l OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le l OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec45655_1316_1_114 u l) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le l OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec45655_1316_1_114 u l) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec45655_1316_1_47 u l).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero u hu)) (ec45655_1316_1_271 u l i hi))))

private theorem ec45655_1316_1_287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_211 ec45655_1316_1_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_211 ec45655_1316_1_241 Bool.false Bool.false (ec45655_1316_1_285 p u l i)

private theorem ec45655_1316_1_288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (l : Real), @LE.le Real Real.instLE l u → ∀ (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 24)) ec45655_1316_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (l : Real) (hl' : @LE.le Real Real.instLE l u) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_209 Bool.false (nat_lit 24) (ec45655_1316_1_286 p u hu l hl' i hi)

private theorem ec45655_1316_1_289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (l : Real), @LE.le Real Real.instLE l u → ∀ (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_218 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_212 ec45655_1316_1_218) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (l : Real) (hl' : @LE.le Real Real.instLE l u) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_212 ec45655_1316_1_218 Bool.false Bool.true (ec45655_1316_1_288 p u hu l hl' i hi)

private theorem ec45655_1316_1_290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real Real.instLE (ec45655_1316_1_157 i) (ec45655_1316_1_120 u l) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_134 ec45655_1316_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_265 p u l i (ec45655_1316_1_157 i) (ec45655_1316_1_120 u l) ec45655_1316_1_134 ec45655_1316_1_150 (ec45655_1316_1_254 p u l i ec45655_1316_1_7 (ec45655_1316_1_157 i) ec45655_1316_1_88 (ec45655_1316_1_282 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_40 (ec45655_1316_1_120 u l) (ec45655_1316_1_222 i) (ec45655_1316_1_280 p u l i))

private theorem ec45655_1316_1_291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @Eq Real (ec45655_1316_1_157 i) (ec45655_1316_1_148 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_143 ec45655_1316_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_266 p u l i (ec45655_1316_1_148 i) (ec45655_1316_1_157 i) ec45655_1316_1_143 ec45655_1316_1_136 (ec45655_1316_1_254 p u l i ec45655_1316_1_18 (ec45655_1316_1_148 i) (ec45655_1316_1_189 i) (ec45655_1316_1_281 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_7 (ec45655_1316_1_157 i) ec45655_1316_1_88 (ec45655_1316_1_282 p u l i))

private theorem ec45655_1316_1_292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_143 ec45655_1316_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_291 p u l i (ec45655_1316_1_113 i).2.1

private theorem ec45655_1316_1_293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 24)) ec45655_1316_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_204 Bool.false (nat_lit 24) (ec45655_1316_1_292 p u l i)

private theorem ec45655_1316_1_294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_134 ec45655_1316_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_290 p u l i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec45655_1316_1_152 i) (ec45655_1316_1_114 u l) hi (ec45655_1316_1_270 i))

private theorem ec45655_1316_1_295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 24)) ec45655_1316_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_205 Bool.false (nat_lit 24) (ec45655_1316_1_294 p u l i hi)

private theorem ec45655_1316_1_296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_147 ec45655_1316_1_223) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_147 ec45655_1316_1_223 Bool.true Bool.false (ec45655_1316_1_261 p u l i ec45655_1316_1_135 Bool.true (nat_lit 18999999) (ec45655_1316_1_259 p u l i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_35 (nat_lit 0) ec45655_1316_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_1316_1_256 p u l i)) (ec45655_1316_1_258 p u l i (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76001704)) (ec45655_1316_1_283 p u l i)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec45655_1316_1_261 p u l i ec45655_1316_1_220 Bool.false (nat_lit 18) (ec45655_1316_1_265 p u l i ec45655_1316_1_51 (ec45655_1316_1_27 p) ec45655_1316_1_178 ec45655_1316_1_181 (ec45655_1316_1_254 p u l i ec45655_1316_1_104 ec45655_1316_1_51 (ec45655_1316_1_244 p u l i) (ec45655_1316_1_274 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_107 (ec45655_1316_1_27 p) (ec45655_1316_1_246 p u l i) (ec45655_1316_1_273 p u l i)) (ec45655_1316_1_70 p)))

private theorem ec45655_1316_1_297 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_230 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_207 ec45655_1316_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_207 ec45655_1316_1_230 Bool.false Bool.false (ec45655_1316_1_295 p u l i hi)

private theorem ec45655_1316_1_298 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @Eq Real (ec45655_1316_1_120 u l) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_1316_1_11 l) (ec45655_1316_1_3 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_149 ec45655_1316_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_263 p u l i (ec45655_1316_1_120 u l) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_1316_1_11 l) (ec45655_1316_1_3 u)) ec45655_1316_1_149 ec45655_1316_1_208 (ec45655_1316_1_254 p u l i ec45655_1316_1_40 (ec45655_1316_1_120 u l) (ec45655_1316_1_222 i) (ec45655_1316_1_280 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec45655_1316_1_256 p u l i) (ec45655_1316_1_11 l) (ec45655_1316_1_3 u) ec45655_1316_1_154 ec45655_1316_1_158 (ec45655_1316_1_258 p u l i ec45655_1316_1_59 (ec45655_1316_1_11 l) (ec45655_1316_1_232 u l i) (ec45655_1316_1_279 p u l i)) (ec45655_1316_1_278 p u l i))

private theorem ec45655_1316_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_221 ec45655_1316_1_215) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_221 ec45655_1316_1_215 Bool.false Bool.false (ec45655_1316_1_261 p u l i ec45655_1316_1_219 Bool.false (nat_lit 49) (ec45655_1316_1_263 p u l i (ec45655_1316_1_49 p) (ec45655_1316_1_17 p) ec45655_1316_1_162 ec45655_1316_1_183 (ec45655_1316_1_254 p u l i ec45655_1316_1_90 (ec45655_1316_1_49 p) (ec45655_1316_1_235 u l i) (ec45655_1316_1_276 p u l i)) (ec45655_1316_1_272 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec45655_1316_1_17 p)).2)) (ec45655_1316_1_261 p u l i ec45655_1316_1_213 Bool.false (nat_lit 49) (ec45655_1316_1_265 p u l i (ec45655_1316_1_3 u) (ec45655_1316_1_45 p) ec45655_1316_1_161 ec45655_1316_1_172 (ec45655_1316_1_254 p u l i ec45655_1316_1_76 (ec45655_1316_1_3 u) (ec45655_1316_1_234 u l i) (ec45655_1316_1_277 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_99 (ec45655_1316_1_45 p) (ec45655_1316_1_243 p u l i) (ec45655_1316_1_275 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false u (ec45655_1316_1_22 p) hu' hu)))

private theorem ec45655_1316_1_300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_149 ec45655_1316_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_298 p u l i ((ec45655_1316_1_47 u l).2.2.2.2.1 (ec45655_1316_1_271 u l i hi))

private theorem ec45655_1316_1_301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 24)) ec45655_1316_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_228 Bool.false (nat_lit 24) (ec45655_1316_1_300 p u l i hi)

private theorem ec45655_1316_1_302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_217 ec45655_1316_1_233) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_217 ec45655_1316_1_233 Bool.false Bool.true (ec45655_1316_1_261 p u l i ec45655_1316_1_214 Bool.false (nat_lit 49) (ec45655_1316_1_265 p u l i (ec45655_1316_1_45 p) (ec45655_1316_1_49 p) ec45655_1316_1_171 ec45655_1316_1_163 (ec45655_1316_1_254 p u l i ec45655_1316_1_99 (ec45655_1316_1_45 p) (ec45655_1316_1_243 p u l i) (ec45655_1316_1_275 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_90 (ec45655_1316_1_49 p) (ec45655_1316_1_235 u l i) (ec45655_1316_1_276 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec45655_1316_1_22 p) (ec45655_1316_1_32 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m_upper p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero u (ec45655_1316_1_22 p) hu hu')))) (ec45655_1316_1_296 p u l i)

private theorem ec45655_1316_1_303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_251 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_245 ec45655_1316_1_251) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_245 ec45655_1316_1_251 Bool.true Bool.false (ec45655_1316_1_302 p u hu hu' l i)

private theorem ec45655_1316_1_304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_211 ec45655_1316_1_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_287 p u l i (ec45655_1316_1_299 p u hu hu' l i)

private theorem ec45655_1316_1_305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_264 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_247 ec45655_1316_1_264) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_247 ec45655_1316_1_264 Bool.false Bool.true (ec45655_1316_1_304 p u hu hu' l i)

private theorem ec45655_1316_1_306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_207 ec45655_1316_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_297 p u l i hi (ec45655_1316_1_301 p u l i hi)

private theorem ec45655_1316_1_307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_242 ec45655_1316_1_238) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_242 ec45655_1316_1_238 Bool.false Bool.true (ec45655_1316_1_306 p u l i hi)

private theorem ec45655_1316_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_261 p u l i

private theorem ec45655_1316_1_309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i

private theorem ec45655_1316_1_310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Nat), Not (@LT.lt Nat instLTNat i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Nat) (h : Not (@LT.lt Nat instLTNat i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) h

private theorem ec45655_1316_1_311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_255 p u l i

private theorem ec45655_1316_1_313 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_124 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_254 p u l i

private theorem ec45655_1316_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_265 p u l i

private theorem ec45655_1316_1_315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_124 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_258 p u l i

private theorem ec45655_1316_1_316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real), @LE.le Real Real.instLE l u → ∀ (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → Not (@LT.lt Nat instLTNat i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (hl' : @LE.le Real Real.instLE l u) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) (h : Not (@LT.lt Nat instLTNat i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (Nat.add ec45655_1316_1_267 ec45655_1316_1_268) (ec45655_1316_1_309 p u l i ec45655_1316_1_267 ec45655_1316_1_268 Bool.true Bool.true (ec45655_1316_1_303 p u hu hu' l i (ec45655_1316_1_309 p u l i ec45655_1316_1_225 ec45655_1316_1_239 Bool.false Bool.false (ec45655_1316_1_308 p u l i ec45655_1316_1_224 Bool.false (nat_lit 18) (ec45655_1316_1_314 p u l i (ec45655_1316_1_27 p) (ec45655_1316_1_17 p) ec45655_1316_1_180 ec45655_1316_1_183 (ec45655_1316_1_313 p u l i ec45655_1316_1_107 (ec45655_1316_1_27 p) (ec45655_1316_1_246 p u l i) (ec45655_1316_1_273 p u l i)) (ec45655_1316_1_272 p u l i) (ec45655_1316_1_43 p))) (ec45655_1316_1_309 p u l i ec45655_1316_1_227 ec45655_1316_1_206 Bool.false Bool.false (ec45655_1316_1_308 p u l i ec45655_1316_1_226 Bool.false (nat_lit 68) (ec45655_1316_1_314 p u l i (ec45655_1316_1_17 p) (ec45655_1316_1_14 i) ec45655_1316_1_182 ec45655_1316_1_187 (ec45655_1316_1_313 p u l i ec45655_1316_1_110 (ec45655_1316_1_17 p) (ec45655_1316_1_250 p u l i) (ec45655_1316_1_269 p u l i)) (ec45655_1316_1_315 p u l i ec45655_1316_1_116 (ec45655_1316_1_14 i) (ec45655_1316_1_312 p u l i) (ec45655_1316_1_311 p u l i)) (ec45655_1316_1_310 p i h))) (ec45655_1316_1_293 p u l i)))) (ec45655_1316_1_305 p u hu hu' l i (ec45655_1316_1_307 p u l i hi (ec45655_1316_1_289 p u hu l hl' i hi (ec45655_1316_1_259 p u l i (ec45655_1316_1_29 i) (ec45655_1316_1_153 i) ec45655_1316_1_188 ec45655_1316_1_151 (ec45655_1316_1_262 p u l i (ec45655_1316_1_14 i) ec45655_1316_1_186 (nat_lit 69) (ec45655_1316_1_313 p u l i ec45655_1316_1_116 (ec45655_1316_1_14 i) (ec45655_1316_1_312 p u l i) (ec45655_1316_1_311 p u l i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec45655_1316_1_256 p u l i) (ec45655_1316_1_148 i) ec45655_1316_1_142 (nat_lit 25) (ec45655_1316_1_315 p u l i ec45655_1316_1_18 (ec45655_1316_1_148 i) (ec45655_1316_1_189 i) (ec45655_1316_1_281 p u l i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec45655_1316_1_14 i) ec45655_1316_1_56 ec45655_1316_1_115 (ec45655_1316_1_29 i) (ec45655_1316_1_153 i) (ec45655_1316_1_24 i (nat_lit 69) ec45655_1316_1_35 (ec45655_1316_1_14 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec45655_1316_1_103 i) (ec45655_1316_1_14 i) (ec45655_1316_1_103 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec45655_1316_1_14 i) ec45655_1316_1_35 (ec45655_1316_1_103 i) ec45655_1316_1_35 (ec45655_1316_1_103 i) (ec45655_1316_1_25 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec45655_1316_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec45655_1316_1_103 i))) (ec45655_1316_1_25 i))) (ec45655_1316_1_24 i (nat_lit 25) ec45655_1316_1_112 (ec45655_1316_1_148 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec45655_1316_1_148 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_1316_1_17 p) (ec45655_1316_1_14 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_1316_1_27 p) (ec45655_1316_1_17 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_51 (ec45655_1316_1_27 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 (Nat.add ec45655_1316_1_89 ec45655_1316_1_105) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_51 (nat_lit 0) (ec45655_1316_1_36 ec45655_1316_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec45655_1316_1_141) (ec45655_1316_1_140 ec45655_1316_1_5 ec45655_1316_1_51 ec45655_1316_1_85 ec45655_1316_1_144) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_141 ec45655_1316_1_89 ec45655_1316_1_105 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_141 ec45655_1316_1_58 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_141 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_35 (nat_lit 0) ec45655_1316_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec45655_1316_1_141) (ec45655_1316_1_145 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_1316_1_216) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_141 ec45655_1316_1_48 ec45655_1316_1_51 ec45655_1316_1_67 ec45655_1316_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_141 ec45655_1316_1_35 ec45655_1316_1_46 (nat_lit 1000000) (ec45655_1316_1_140 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_1316_1_216)) (ec45655_1316_1_145 ec45655_1316_1_5 ec45655_1316_1_51 ec45655_1316_1_85 ec45655_1316_1_144) ec45655_1316_1_118))) (ec45655_1316_1_70 p)) (ec45655_1316_1_43 p)) (ec45655_1316_1_310 p i h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 (Nat.add ec45655_1316_1_130 ec45655_1316_1_133) ec45655_1316_1_56 ec45655_1316_1_115 (Nat.mul (nat_lit 69) ec45655_1316_1_61) (Nat.mul (nat_lit 25) ec45655_1316_1_86) (ec45655_1316_1_203 ec45655_1316_1_35 ec45655_1316_1_61 (nat_lit 69) (ec45655_1316_1_190 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 476)) ec45655_1316_1_248)) (ec45655_1316_1_201 ec45655_1316_1_112 ec45655_1316_1_86 (nat_lit 25) (ec45655_1316_1_191 ec45655_1316_1_6 ec45655_1316_1_112 ec45655_1316_1_83 ec45655_1316_1_237)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_193 ec45655_1316_1_130 ec45655_1316_1_133 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_193 ec45655_1316_1_56 ec45655_1316_1_33 ec45655_1316_1_79 ec45655_1316_1_100 (ec45655_1316_1_201 ec45655_1316_1_35 ec45655_1316_1_62 (nat_lit 69) (ec45655_1316_1_191 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 476)) ec45655_1316_1_248)) (ec45655_1316_1_203 ec45655_1316_1_16 ec45655_1316_1_95 (nat_lit 25) (ec45655_1316_1_190 ec45655_1316_1_19 ec45655_1316_1_16 ec45655_1316_1_160 ec45655_1316_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 (Nat.add ec45655_1316_1_138 ec45655_1316_1_139) ec45655_1316_1_56 ec45655_1316_1_33 (Nat.mul (nat_lit 69) ec45655_1316_1_68) (Nat.mul (nat_lit 25) ec45655_1316_1_81) (ec45655_1316_1_169 ec45655_1316_1_35 ec45655_1316_1_68 (nat_lit 69) (ec45655_1316_1_165 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3104)) ec45655_1316_1_240)) (ec45655_1316_1_170 ec45655_1316_1_16 ec45655_1316_1_81 (nat_lit 25) (ec45655_1316_1_164 ec45655_1316_1_4 ec45655_1316_1_16 ec45655_1316_1_71 ec45655_1316_1_229)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_168 ec45655_1316_1_138 ec45655_1316_1_139 Bool.true Bool.false (ec45655_1316_1_173 ec45655_1316_1_128 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_168 ec45655_1316_1_56 ec45655_1316_1_34 ec45655_1316_1_82 ec45655_1316_1_102 (ec45655_1316_1_170 ec45655_1316_1_35 ec45655_1316_1_65 (nat_lit 69) (ec45655_1316_1_164 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3104)) ec45655_1316_1_240)) (ec45655_1316_1_169 ec45655_1316_1_13 ec45655_1316_1_91 (nat_lit 100) (ec45655_1316_1_165 ec45655_1316_1_23 ec45655_1316_1_13 ec45655_1316_1_109 ec45655_1316_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 (Nat.add ec45655_1316_1_123 ec45655_1316_1_132) ec45655_1316_1_56 ec45655_1316_1_34 (Nat.mul (nat_lit 69) ec45655_1316_1_60) (Nat.mul (nat_lit 100) ec45655_1316_1_93) (ec45655_1316_1_202 ec45655_1316_1_35 ec45655_1316_1_60 (nat_lit 69) (ec45655_1316_1_195 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec45655_1316_1_249)) (ec45655_1316_1_200 ec45655_1316_1_13 ec45655_1316_1_93 (nat_lit 100) (ec45655_1316_1_199 ec45655_1316_1_20 ec45655_1316_1_13 ec45655_1316_1_159 ec45655_1316_1_192)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_194 ec45655_1316_1_123 ec45655_1316_1_132 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_194 ec45655_1316_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec45655_1316_1_111) ec45655_1316_1_80 ec45655_1316_1_94 (ec45655_1316_1_200 ec45655_1316_1_35 ec45655_1316_1_63 (nat_lit 69) (ec45655_1316_1_199 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec45655_1316_1_249)) (ec45655_1316_1_202 ec45655_1316_1_111 ec45655_1316_1_87 (nat_lit 100) (ec45655_1316_1_195 ec45655_1316_1_12 ec45655_1316_1_111 ec45655_1316_1_74 ec45655_1316_1_236)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_194 ec45655_1316_1_121 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_194 ec45655_1316_1_111 ec45655_1316_1_13 ec45655_1316_1_77 ec45655_1316_1_96 (ec45655_1316_1_199 ec45655_1316_1_12 ec45655_1316_1_111 ec45655_1316_1_74 ec45655_1316_1_236) (ec45655_1316_1_195 ec45655_1316_1_20 ec45655_1316_1_13 ec45655_1316_1_159 ec45655_1316_1_192) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec45655_1316_1_173 ec45655_1316_1_131 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec45655_1316_1_13) ec45655_1316_1_16 ec45655_1316_1_101 ec45655_1316_1_73 (ec45655_1316_1_170 ec45655_1316_1_13 ec45655_1316_1_97 (nat_lit 4) (ec45655_1316_1_164 ec45655_1316_1_23 ec45655_1316_1_13 ec45655_1316_1_109 ec45655_1316_1_166)) (ec45655_1316_1_165 ec45655_1316_1_4 ec45655_1316_1_16 ec45655_1316_1_71 ec45655_1316_1_229) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 16) (nat_lit 4) (nat_lit 2) ((by decide +kernel)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_193 ec45655_1316_1_122 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_193 ec45655_1316_1_16 ec45655_1316_1_112 ec45655_1316_1_92 ec45655_1316_1_75 (ec45655_1316_1_191 ec45655_1316_1_19 ec45655_1316_1_16 ec45655_1316_1_160 ec45655_1316_1_197) (ec45655_1316_1_190 ec45655_1316_1_6 ec45655_1316_1_112 ec45655_1316_1_83 ec45655_1316_1_237) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec45655_1316_1_108 Bool.false (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))))))))) ((by decide +kernel))

private theorem ec45655_2140_1_27 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec45655_2140_1_80 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec45655_2140_1_60) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec45655_2140_1_60 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec45655_2140_1_60

private theorem ec45655_2140_1_89 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec45655_2140_1_49 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_92 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s ec45655_2140_1_49 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_94 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_107 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44) ec45655_2140_1_63 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_116 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s ec45655_2140_1_63 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_125 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec45655_2140_1_126 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

private theorem ec45655_2140_1_129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec45655_2140_1_61 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec45655_2140_1_61) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec45655_2140_1_61 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

private theorem ec45655_2140_1_131 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec45655_2140_1_50)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec45655_2140_1_50) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec45655_2140_1_50

private theorem ec45655_2140_1_132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec45655_2140_1_133 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec45655_2140_1_143 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec45655_2140_1_137 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2140_1_137 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2140_1_137

private theorem ec45655_2140_1_171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec45655_2140_1_60) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec45655_2140_1_60 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec45655_2140_1_192 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec45655_2140_1_197 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec45655_2140_1_203 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec45655_2140_1_220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_62 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2140_1_62 p) ec45655_2140_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2140_1_62 p) ec45655_2140_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec45655_2140_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_62 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_62 p) → @LE.le Real Real.instLE (ec45655_2140_1_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2140_1_62 p) ec45655_2140_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec45655_2140_1_62 p) ec45655_2140_1_50 ((by decide +kernel))).2

private theorem ec45655_2140_1_222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec45655_2140_1_212 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec45655_2140_1_212 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec45655_2140_1_212 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec45655_2140_1_245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2140_1_137 (ec45655_2140_1_53 p)) (ec45655_2140_1_53 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_143 (ec45655_2140_1_53 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec45655_2140_1_264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2140_1_127 (ec45655_2140_1_59 p)) (ec45655_2140_1_59 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2140_1_127 (ec45655_2140_1_59 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec45655_2140_1_61)

private theorem ec45655_2140_1_284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec45655_2140_1_235 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec45655_2140_1_235 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec45655_2140_1_27 p).1

private theorem ec45655_2140_1_291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2140_1_242 (ec45655_2140_1_43 p u i)) (ec45655_2140_1_43 p u i) Bool.false (nat_lit 16) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2140_1_242 (ec45655_2140_1_43 p u i) Bool.false (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))

private theorem ec45655_2140_1_303 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273

private theorem ec45655_2140_1_305 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 ec45655_2140_1_56 ec45655_2140_1_273 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273

private theorem ec45655_2140_1_307 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273

private theorem ec45655_2140_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_49 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_114 (ec45655_2140_1_330 p)

private theorem ec45655_2140_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p) ec45655_2140_1_63 (ec45655_2140_1_327 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_119 (ec45655_2140_1_327 p)

private theorem ec45655_2140_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_63 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_121 (ec45655_2140_1_327 p)

private theorem ec45655_2140_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p) ec45655_2140_1_49 (ec45655_2140_1_330 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_92 (ec45655_2140_1_330 p)

private theorem ec45655_2140_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_49 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_122 (ec45655_2140_1_330 p)

private theorem ec45655_2140_1_363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_63 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_117 (ec45655_2140_1_327 p)

private theorem ec45655_2140_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2140_1_356 p)

private theorem ec45655_2140_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_356 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2140_1_356 p)

private theorem ec45655_2140_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LT.lt Real Real.instLT (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LE.le Real Real.instLE (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LE.le Real Real.instLE (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LE.le Real Real.instLE (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_285 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_285 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)

private theorem ec45655_2140_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) ec45655_2140_1_149 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) (Nat.mul (Nat.succ n) ec45655_2140_1_149) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2140_1_356 p) ec45655_2140_1_149

private theorem ec45655_2140_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_411 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_411 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_411 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_411 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (@LE.le Real Real.instLE (ec45655_2140_1_411 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec45655_2140_1_411 p)

private theorem ec45655_2140_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_411 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_411 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_411 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (@LE.le Real Real.instLE (ec45655_2140_1_411 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_417 p).2

private theorem ec45655_2140_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_118 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)

private theorem ec45655_2140_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)

private theorem ec45655_2140_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_118 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)

private theorem ec45655_2140_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)

private theorem ec45655_2140_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_438 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_438 p u l i) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_438 p u l i) (Nat.add k l_1) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_438 p u l i)

private theorem ec45655_2140_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec45655_2140_1_300 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 16) (ec45655_2140_1_43 p u i))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_300 p u i) (ec45655_2140_1_43 p u i) Bool.false (nat_lit 16) (nat_lit 0) (ec45655_2140_1_291 p u i)

private theorem ec45655_2140_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LT.lt Real Real.instLT (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LE.le Real Real.instLE (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LE.le Real Real.instLE (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LE.le Real Real.instLE (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_43 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_459 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_43 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_459 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)

private theorem ec45655_2140_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) ec45655_2140_1_201 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) ec45655_2140_1_243 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) (Nat.add ec45655_2140_1_201 ec45655_2140_1_243) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_356 p) ec45655_2140_1_201 ec45655_2140_1_243

private theorem ec45655_2140_1_516 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 ec45655_2140_1_4 ec45655_2140_1_173 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 ec45655_2140_1_4 ec45655_2140_1_136 ec45655_2140_1_173 ec45655_2140_1_305

private theorem ec45655_2140_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p) ec45655_2140_1_21 (ec45655_2140_1_281 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_94 (ec45655_2140_1_330 p) ec45655_2140_1_21 (ec45655_2140_1_59 p) (ec45655_2140_1_281 p) (ec45655_2140_1_360 p)

private theorem ec45655_2140_1_615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p) ec45655_2140_1_15 (ec45655_2140_1_170 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_116 (ec45655_2140_1_327 p) ec45655_2140_1_15 (ec45655_2140_1_249 p) (ec45655_2140_1_170 p) (ec45655_2140_1_358 p)

private theorem ec45655_2140_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_63 ec45655_2140_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_363 p ec45655_2140_1_15 (ec45655_2140_1_249 p) (ec45655_2140_1_170 p) (ec45655_2140_1_358 p)

private theorem ec45655_2140_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_498 p u i) ec45655_2140_1_259) (ec45655_2140_1_498 p u i) Bool.false (nat_lit 1) (nat_lit 8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec45655_2140_1_498 p u i) ec45655_2140_1_259 Bool.false (nat_lit 1) (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec45655_2140_1_237 Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))

private theorem ec45655_2140_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p)) (ec45655_2140_1_53 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_63 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_359 p (nat_lit 1) (ec45655_2140_1_53 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec45655_2140_1_615 p)

private theorem ec45655_2140_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) ec45655_2140_1_45 (ec45655_2140_1_214 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_449 p u l i ec45655_2140_1_45 (ec45655_2140_1_300 p u i) (ec45655_2140_1_214 p u l i) (ec45655_2140_1_442 p u l i)

private theorem ec45655_2140_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec45655_2140_1_464 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec45655_2140_1_424 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_464 p) (ec45655_2140_1_424 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2140_1_81 (ec45655_2140_1_424 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec45655_2140_1_800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) ec45655_2140_1_19 (ec45655_2140_1_142 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_449 p u l i ec45655_2140_1_19 l (ec45655_2140_1_142 p u i) (ec45655_2140_1_707 p u l i)

private theorem ec45655_2140_1_846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_43 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_118 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_444 p u l i (nat_lit 1) (ec45655_2140_1_43 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec45655_2140_1_800 p u l i)

private theorem ec45655_2140_1_854 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec45655_2140_1_424 p) (ec45655_2140_1_464 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec45655_2140_1_464 p) (ec45655_2140_1_424 p) (ec45655_2140_1_731 p)

private theorem ec45655_2140_1_910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) (Nat.add ec45655_2140_1_166 ec45655_2140_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2140_1_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec45655_2140_1_53 p)) (ec45655_2140_1_249 p) ec45655_2140_1_166 ec45655_2140_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2140_1_356 p) (ec45655_2140_1_53 p) ec45655_2140_1_108 (nat_lit 10) (ec45655_2140_1_363 p (nat_lit 1) (ec45655_2140_1_53 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec45655_2140_1_615 p))) (ec45655_2140_1_359 p ec45655_2140_1_15 (ec45655_2140_1_249 p) (ec45655_2140_1_170 p) (ec45655_2140_1_358 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_249 p) (ec45655_2140_1_53 p) Bool.false (nat_lit 10) (nat_lit 0) (ec45655_2140_1_245 p))

private theorem ec45655_2140_1_972 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_136 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 (Nat.add ec45655_2140_1_195 ec45655_2140_1_234) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_136 (nat_lit 0) (ec45655_2140_1_70 ec45655_2140_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec45655_2140_1_310) (ec45655_2140_1_303 ec45655_2140_1_4 ec45655_2140_1_136 ec45655_2140_1_173 ec45655_2140_1_305) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_2140_1_310 ec45655_2140_1_195 ec45655_2140_1_234 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_2140_1_310 ec45655_2140_1_153 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_2140_1_310 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_81 (nat_lit 0) ec45655_2140_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec45655_2140_1_310) (ec45655_2140_1_307 (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_2140_1_516) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_2140_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec45655_2140_1_81) ec45655_2140_1_136 ec45655_2140_1_165 ec45655_2140_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_2140_1_310 ec45655_2140_1_81 ec45655_2140_1_91 (nat_lit 1000000) (ec45655_2140_1_303 (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_2140_1_516)) (ec45655_2140_1_307 ec45655_2140_1_4 ec45655_2140_1_136 ec45655_2140_1_173 ec45655_2140_1_305) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_2140_1_136 ec45655_2140_1_81 Bool.false (nat_lit 1000000) (nat_lit 0) ec45655_2140_1_80)))

private theorem ec45655_2140_1_975 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_53 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_136 (ec45655_2140_1_53 p) ec45655_2140_1_972 (ec45655_2140_1_171 p)

private theorem ec45655_2140_1_977 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_62 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_53 p) (ec45655_2140_1_62 p) (ec45655_2140_1_975 p) (ec45655_2140_1_132 p)

private theorem ec45655_2140_1_981 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_53 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2140_1_249 p) (ec45655_2140_1_53 p) Bool.false (nat_lit 10) (nat_lit 1) (ec45655_2140_1_245 p) ((by decide +kernel))).1 (ec45655_2140_1_975 p)

private theorem ec45655_2140_1_985 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_257 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_260 p) (ec45655_2140_1_257 p) ((ec45655_2140_1_220 p).1 (ec45655_2140_1_977 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec45655_2140_1_257 p) (ec45655_2140_1_260 p) (ec45655_2140_1_131 p))

private theorem ec45655_2140_1_989 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_59 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_257 p) (ec45655_2140_1_59 p) (ec45655_2140_1_985 p) (ec45655_2140_1_284 p)

private theorem ec45655_2140_1_1027 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)

private theorem ec45655_2140_1_1029 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)

private theorem ec45655_2140_1_1030 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)

private theorem ec45655_2140_1_1031 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)

private theorem ec45655_2140_1_1032 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1041 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1051 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_250 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_89 (ec45655_2140_1_330 p) (Nat.add ec45655_2140_1_211 ec45655_2140_1_231) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_250 p) (nat_lit 0) ec45655_2140_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2140_1_364 p)) (ec45655_2140_1_357 p (nat_lit 1) (ec45655_2140_1_250 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec45655_2140_1_614 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_364 p) ec45655_2140_1_211 ec45655_2140_1_231 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2140_1_364 p) ec45655_2140_1_189 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_364 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_59 p) (nat_lit 0) ec45655_2140_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2140_1_364 p)) (ec45655_2140_1_361 p ec45655_2140_1_21 (ec45655_2140_1_59 p) (ec45655_2140_1_281 p) (ec45655_2140_1_360 p)) (ec45655_2140_1_989 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2140_1_364 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec45655_2140_1_59 p)) (ec45655_2140_1_250 p) ec45655_2140_1_186 ec45655_2140_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2140_1_364 p) (ec45655_2140_1_59 p) ec45655_2140_1_146 (nat_lit 4) (ec45655_2140_1_357 p ec45655_2140_1_21 (ec45655_2140_1_59 p) (ec45655_2140_1_281 p) (ec45655_2140_1_360 p))) (ec45655_2140_1_361 p (nat_lit 1) (ec45655_2140_1_250 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec45655_2140_1_614 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_250 p) (ec45655_2140_1_59 p) Bool.false (nat_lit 4) (nat_lit 0) (ec45655_2140_1_264 p))))

private theorem ec45655_2140_1_1080 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_43 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) (Nat.add ec45655_2140_1_253 ec45655_2140_1_397) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_43 p u i) (nat_lit 0) ec45655_2140_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2140_1_438 p u l i)) (ec45655_2140_1_846 p u l i) (nat_lit 14) ((by decide +kernel)) (ec45655_2140_1_450 p u l i ec45655_2140_1_253 ec45655_2140_1_397 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_2140_1_438 p u l i) (ec45655_2140_1_43 p u i) l ec45655_2140_1_162 ec45655_2140_1_183 (ec45655_2140_1_846 p u l i) (ec45655_2140_1_441 p u l i ec45655_2140_1_19 l (ec45655_2140_1_142 p u i) (ec45655_2140_1_707 p u l i)) hi) (ec45655_2140_1_450 p u l i ec45655_2140_1_283 ec45655_2140_1_276 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_438 p u l i) l (ec45655_2140_1_300 p u i) ec45655_2140_1_188 ec45655_2140_1_209 (ec45655_2140_1_444 p u l i ec45655_2140_1_19 l (ec45655_2140_1_142 p u i) (ec45655_2140_1_707 p u l i)) (ec45655_2140_1_441 p u l i ec45655_2140_1_45 (ec45655_2140_1_300 p u i) (ec45655_2140_1_214 p u l i) (ec45655_2140_1_442 p u l i)) hi') (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_2140_1_438 p u l i) (ec45655_2140_1_300 p u i) (ec45655_2140_1_87 p u i) ec45655_2140_1_207 ec45655_2140_1_181 (ec45655_2140_1_444 p u l i ec45655_2140_1_45 (ec45655_2140_1_300 p u i) (ec45655_2140_1_214 p u l i) (ec45655_2140_1_442 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec45655_2140_1_438 p u l i) (ec45655_2140_1_43 p u i) ec45655_2140_1_159 (nat_lit 16) (ec45655_2140_1_441 p u l i (nat_lit 1) (ec45655_2140_1_43 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec45655_2140_1_800 p u l i))) (ec45655_2140_1_458 p u i))))

private theorem ec45655_2140_1_1091 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_387 p).1 (ec45655_2140_1_107 (ec45655_2140_1_327 p) ec45655_2140_1_312 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_249 p) (nat_lit 0) ec45655_2140_1_151 (ec45655_2140_1_368 p) (ec45655_2140_1_616 p) (nat_lit 0) ((by decide +kernel)) (ec45655_2140_1_483 p Bool.true Bool.false (ec45655_2140_1_400 p Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_356 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_53 p) (nat_lit 0) ec45655_2140_1_93 (ec45655_2140_1_367 p) (ec45655_2140_1_703 p) (ec45655_2140_1_975 p))) (ec45655_2140_1_910 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_295 p) (ec45655_2140_1_285 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2140_1_224 p) (ec45655_2140_1_62 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_250 p) (ec45655_2140_1_224 p) (ec45655_2140_1_1051 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec45655_2140_1_224 p) (ec45655_2140_1_250 p) (ec45655_2140_1_129 p))) (ec45655_2140_1_977 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec45655_2140_1_285 p) (ec45655_2140_1_295 p) (ec45655_2140_1_222 p)))

private theorem ec45655_2140_1_1093 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_455 (ec45655_2140_1_1021 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_455 (ec45655_2140_1_261 p) (ec45655_2140_1_1021 p s) (ec45655_2140_1_1030 p s)

private theorem ec45655_2140_1_1094 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_464 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_424 p) (ec45655_2140_1_464 p) ((ec45655_2140_1_421 p).1 (ec45655_2140_1_1091 p)) (ec45655_2140_1_854 p)

private theorem ec45655_2140_1_1102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) ↦ (ec45655_2140_1_481 p u i).1 (ec45655_2140_1_1080 p u l i hi hi') (ec45655_2140_1_1094 p)

private theorem ec45655_2140_1_1104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_586 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_498 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 8))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2140_1_586 p u i) (ec45655_2140_1_498 p u i) Bool.false (nat_lit 1) (nat_lit 8) (ec45655_2140_1_655 p u i) ((by decide +kernel))).1 (ec45655_2140_1_1102 p u l i hi hi')

private theorem ec45655_2140_1_1106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_453 (ec45655_2140_1_1018 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_453 (ec45655_2140_1_324 p) (ec45655_2140_1_1018 p s) (ec45655_2140_1_1093 p s)

private theorem ec45655_2140_1_1146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_445 (ec45655_2140_1_1017 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_445 ec45655_2140_1_33 (ec45655_2140_1_1017 p s) (ec45655_2140_1_1106 p s)

private theorem ec45655_2140_1_1185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_435 (ec45655_2140_1_1014 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_435 ec45655_2140_1_29 (ec45655_2140_1_1014 p s) (ec45655_2140_1_1146 p s)

private theorem ec45655_2140_1_1205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_429 (ec45655_2140_1_1012 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_429 (ec45655_2140_1_304 p) (ec45655_2140_1_1012 p s) (ec45655_2140_1_1185 p s)

private theorem ec45655_2140_1_1222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_416 (ec45655_2140_1_1009 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_416 ec45655_2140_1_32 (ec45655_2140_1_1009 p s) (ec45655_2140_1_1205 p s)

private theorem ec45655_2140_1_1238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_404 (ec45655_2140_1_1006 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_404 (ec45655_2140_1_98 p) (ec45655_2140_1_1006 p s) (ec45655_2140_1_1222 p s)

private theorem ec45655_2140_1_1255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_394 (ec45655_2140_1_1004 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_394 (ec45655_2140_1_290 p) (ec45655_2140_1_1004 p s) (ec45655_2140_1_1238 p s)

private theorem ec45655_2140_1_1269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_388 (ec45655_2140_1_999 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_388 (ec45655_2140_1_258 p) (ec45655_2140_1_999 p s) (ec45655_2140_1_1255 p s)

private theorem ec45655_2140_1_1282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_385 (ec45655_2140_1_996 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_385 (ec45655_2140_1_40 p) (ec45655_2140_1_996 p s) (ec45655_2140_1_1269 p s)

private theorem ec45655_2140_1_1289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_377 (ec45655_2140_1_992 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_377 (ec45655_2140_1_123 p) (ec45655_2140_1_992 p s) (ec45655_2140_1_1282 p s)

private theorem ec45655_2140_1_1290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_377) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_377 (ec45655_2140_1_123 p) (ec45655_2140_1_992 p s) (ec45655_2140_1_1282 p s)

private theorem ec45655_2140_1_1295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_41 ec45655_2140_1_471 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_123 p) ec45655_2140_1_41) (Nat.add ec45655_2140_1_600 ec45655_2140_1_471) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1032 p s (ec45655_2140_1_123 p) ec45655_2140_1_41 ec45655_2140_1_600 ec45655_2140_1_471 (ec45655_2140_1_1290 p s)

private theorem ec45655_2140_1_1302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_372 (ec45655_2140_1_983 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_372 (ec45655_2140_1_415 p) (ec45655_2140_1_983 p s) (ec45655_2140_1_1289 p s)

private theorem ec45655_2140_1_1309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_353 (ec45655_2140_1_976 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_353 (ec45655_2140_1_431 p) (ec45655_2140_1_976 p s) (ec45655_2140_1_1302 p s)

private theorem ec45655_2140_1_1317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_342 (ec45655_2140_1_969 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_342 (ec45655_2140_1_221 p) (ec45655_2140_1_969 p s) (ec45655_2140_1_1309 p s)

private theorem ec45655_2140_1_1327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_339 (ec45655_2140_1_964 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_339 (ec45655_2140_1_113 p) (ec45655_2140_1_964 p s) (ec45655_2140_1_1317 p s)

private theorem ec45655_2140_1_1341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_332 (ec45655_2140_1_960 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_332 (ec45655_2140_1_270 p) (ec45655_2140_1_960 p s) (ec45655_2140_1_1327 p s)

private theorem ec45655_2140_1_1351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_321 (ec45655_2140_1_945 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_321 (ec45655_2140_1_0 s) (ec45655_2140_1_945 p s) (ec45655_2140_1_1341 p s)

private theorem ec45655_2140_1_1361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_302 (ec45655_2140_1_935 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_302 (ec45655_2140_1_322 p) (ec45655_2140_1_935 p s) (ec45655_2140_1_1351 p s)

private theorem ec45655_2140_1_1375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_292 (ec45655_2140_1_932 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_292 ec45655_2140_1_34 (ec45655_2140_1_932 p s) (ec45655_2140_1_1361 p s)

private theorem ec45655_2140_1_1382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_286 (ec45655_2140_1_919 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_286 (ec45655_2140_1_350 p s) (ec45655_2140_1_919 p s) (ec45655_2140_1_1375 p s)

private theorem ec45655_2140_1_1395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_282 (ec45655_2140_1_913 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_282 ec45655_2140_1_42 (ec45655_2140_1_913 p s) (ec45655_2140_1_1382 p s)

private theorem ec45655_2140_1_1402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_263 (ec45655_2140_1_908 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_263 ec45655_2140_1_35 (ec45655_2140_1_908 p s) (ec45655_2140_1_1395 p s)

private theorem ec45655_2140_1_1406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_251 (ec45655_2140_1_903 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_251 ec45655_2140_1_30 (ec45655_2140_1_903 p s) (ec45655_2140_1_1402 p s)

private theorem ec45655_2140_1_1414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_236 (ec45655_2140_1_879 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_236 (ec45655_2140_1_344 p s) (ec45655_2140_1_879 p) (ec45655_2140_1_1406 p s)

private theorem ec45655_2140_1_1424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_227 (ec45655_2140_1_869 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_227 ec45655_2140_1_37 (ec45655_2140_1_869 p) (ec45655_2140_1_1414 p s)

private theorem ec45655_2140_1_1431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_217 (ec45655_2140_1_823 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_217 (ec45655_2140_1_467 p) (ec45655_2140_1_823 p) (ec45655_2140_1_1424 p s)

private theorem ec45655_2140_1_1443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_205 (ec45655_2140_1_687 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_205 (ec45655_2140_1_560 p) (ec45655_2140_1_687 p) (ec45655_2140_1_1431 p s)

private theorem ec45655_2140_1_1454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_178 (ec45655_2140_1_567 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_178 (ec45655_2140_1_320 p) (ec45655_2140_1_567 p) (ec45655_2140_1_1443 p s)

private theorem ec45655_2140_1_1464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_154 (ec45655_2140_1_466 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_154 ec45655_2140_1_255 (ec45655_2140_1_466 p) (ec45655_2140_1_1454 p s)

private theorem ec45655_2140_1_1475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_90 ec45655_2140_1_337 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_90 (ec45655_2140_1_269 p) ec45655_2140_1_337 (ec45655_2140_1_1464 p s)

private theorem ec45655_2140_1_1483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_58 ec45655_2140_1_248 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_58 ec45655_2140_1_168 ec45655_2140_1_248 (ec45655_2140_1_1475 p s)

private theorem ec45655_2140_1_1496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_8 ec45655_2140_1_41 ec45655_2140_1_172 (ec45655_2140_1_1483 p s)

private theorem ec45655_2140_1_1640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_123 p) ec45655_2140_1_41) (Nat.add ec45655_2140_1_600 ec45655_2140_1_471) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1295 p s (ec45655_2140_1_1496 p s)

private theorem ec45655_2140_1_1654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_261 p) (ec45655_2140_1_135 p ec45655_2140_1_41) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_665 ec45655_2140_1_720) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1041 p s (ec45655_2140_1_261 p) (ec45655_2140_1_135 p ec45655_2140_1_41) ec45655_2140_1_665 ec45655_2140_1_720 (ec45655_2140_1_1027 p s ec45655_2140_1_455 (ec45655_2140_1_261 p) (ec45655_2140_1_1021 p s) (ec45655_2140_1_1030 p s)) (ec45655_2140_1_1640 p s)

private theorem ec45655_2140_1_1657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_665 ec45655_2140_1_720) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1654 p s ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2140_1_250 p) (ec45655_2140_1_59 p) Bool.false (nat_lit 4) (nat_lit 1) (ec45655_2140_1_264 p) ((by decide +kernel))).1 (ec45655_2140_1_989 p))

private theorem ec45655_2355_1_7 :
    ∀ (u : Real), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true u))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv u)) (And (@LT.lt Real Real.instLT u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv u)) (@LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true u

private theorem ec45655_2355_1_36 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec45655_2355_1_24) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec45655_2355_1_24 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec45655_2355_1_24

private theorem ec45655_2355_1_46 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec45655_2355_1_27 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_2355_1_27 p)

private theorem ec45655_2355_1_52 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_27 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LE.le Real Real.instLE (ec45655_2355_1_27 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec45655_2355_1_27 p)

private theorem ec45655_2355_1_65 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_54 p i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_54 p i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_2355_1_54 p i)

private theorem ec45655_2355_1_66 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_54 p i) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_54 p i) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec45655_2355_1_54 p i)

private theorem ec45655_2355_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec45655_2355_1_88 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec45655_2355_1_24) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec45655_2355_1_24 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec45655_2355_1_102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) ec45655_2355_1_30)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) ec45655_2355_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) ec45655_2355_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec45655_2355_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_27 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LE.le Real Real.instLE (ec45655_2355_1_27 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) ec45655_2355_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_52 p ec45655_2355_1_30 ((by decide +kernel))

private theorem ec45655_2355_1_104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) ec45655_2355_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) ec45655_2355_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec45655_2355_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_27 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LE.le Real Real.instLE (ec45655_2355_1_27 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2355_1_27 p) ec45655_2355_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2355_1_102 p).2

private theorem ec45655_2355_1_111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec45655_2355_1_105 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_105 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_2355_1_105 p)

private theorem ec45655_2355_1_116 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_109 p i) (ec45655_2355_1_109 p i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec45655_2355_1_109 p i)

private theorem ec45655_2355_1_117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_110 p i) (ec45655_2355_1_110 p i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec45655_2355_1_110 p i)

private theorem ec45655_2355_1_137 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2355_1_67 (ec45655_2355_1_25 p)) (ec45655_2355_1_25 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2355_1_67 (ec45655_2355_1_25 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec45655_2355_1_31)

private theorem ec45655_2355_1_142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec45655_2355_1_120 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_2355_1_120 (ec45655_2355_1_12 p i))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_2355_1_120 (ec45655_2355_1_12 p i))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec45655_2355_1_12 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec45655_2355_1_120))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec45655_2355_1_12 p i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_2355_1_120 (ec45655_2355_1_12 p i)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec45655_2355_1_120 → @LE.le Real Real.instLE ec45655_2355_1_120 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec45655_2355_1_12 p i)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_2355_1_120 (ec45655_2355_1_12 p i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true ec45655_2355_1_120 (ec45655_2355_1_12 p i)).2

private theorem ec45655_2355_1_145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_126 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LT.lt Real Real.instLT (ec45655_2355_1_126 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_27 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_126 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_27 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec45655_2355_1_126 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_126 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LE.le Real Real.instLE (ec45655_2355_1_126 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_27 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_126 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_27 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2355_1_126 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_27 p) → @LE.le Real Real.instLE (ec45655_2355_1_27 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_126 p) → @LE.le Real Real.instLE (ec45655_2355_1_126 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_27 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_126 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_27 p) (ec45655_2355_1_126 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_27 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_126 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2355_1_27 p) (ec45655_2355_1_126 p)

private theorem ec45655_2355_1_147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_25 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_134 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_25 p) → @LT.lt Real Real.instLT (ec45655_2355_1_134 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_134 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec45655_2355_1_134 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_25 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_134 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_25 p) → @LE.le Real Real.instLE (ec45655_2355_1_134 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_134 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2355_1_134 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_25 p) → @LE.le Real Real.instLE (ec45655_2355_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_134 p) → @LE.le Real Real.instLE (ec45655_2355_1_134 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_25 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_134 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_25 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_134 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)

private theorem ec45655_2355_1_151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_25 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_134 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_25 p) → @LE.le Real Real.instLE (ec45655_2355_1_134 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_134 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2355_1_134 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_25 p) → @LE.le Real Real.instLE (ec45655_2355_1_25 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_134 p) → @LE.le Real Real.instLE (ec45655_2355_1_134 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_25 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_134 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_25 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_134 p)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2355_1_147 p).2.2.2.2

private theorem ec45655_2355_1_152 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138

private theorem ec45655_2355_1_154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138

private theorem ec45655_2355_1_157 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138 ec45655_2355_1_33 ec45655_2355_1_138 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138

private theorem ec45655_2355_1_158 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec45655_2355_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec45655_2355_1_42)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_2355_1_127 ec45655_2355_1_42 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec45655_2355_1_170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_166 p i) (ec45655_2355_1_166 p i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec45655_2355_1_166 p i)

private theorem ec45655_2355_1_172 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_163 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_163 p) → @LT.lt Real Real.instLT u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_163 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_163 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_163 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_163 p) → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_163 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_163 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_163 p) → @LE.le Real Real.instLE (ec45655_2355_1_163 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true u))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true u))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2355_1_163 p) u

private theorem ec45655_2355_1_175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_163 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_163 p) → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_163 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_163 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_163 p) → @LE.le Real Real.instLE (ec45655_2355_1_163 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true u))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true u))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) ↦ (ec45655_2355_1_172 p u).2.2.2.2

private theorem ec45655_2355_1_178 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_165 p i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_20 u) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_165 p i) → @LT.lt Real Real.instLT (ec45655_2355_1_20 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_165 p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_20 u) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_165 p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec45655_2355_1_20 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_165 p i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_20 u) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_165 p i) → @LE.le Real Real.instLE (ec45655_2355_1_20 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_165 p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_20 u) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2355_1_165 p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2355_1_20 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_165 p i) → @LE.le Real Real.instLE (ec45655_2355_1_165 p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_20 u) → @LE.le Real Real.instLE (ec45655_2355_1_20 u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_165 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_20 u)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_165 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_20 u)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)

private theorem ec45655_2355_1_179 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167

private theorem ec45655_2355_1_180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p)

private theorem ec45655_2355_1_181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p)

private theorem ec45655_2355_1_182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p) ec45655_2355_1_23 (ec45655_2355_1_164 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p)

private theorem ec45655_2355_1_183 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167 ec45655_2355_1_34 ec45655_2355_1_167 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167

private theorem ec45655_2355_1_188 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167

private theorem ec45655_2355_1_204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec45655_2355_1_201 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_201 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_201 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2355_1_201 p))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_201 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec45655_2355_1_201 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_201 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2355_1_201 p))) (@LE.le Real Real.instLE (ec45655_2355_1_201 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec45655_2355_1_201 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec45655_2355_1_201 p)

private theorem ec45655_2355_1_236 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138 ec45655_2355_1_3 ec45655_2355_1_89 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138 ec45655_2355_1_3 ec45655_2355_1_71 ec45655_2355_1_89 ec45655_2355_1_157

private theorem ec45655_2355_1_273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p) ec45655_2355_1_6 (ec45655_2355_1_87 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p) ec45655_2355_1_6 (ec45655_2355_1_126 p) (ec45655_2355_1_87 p) (ec45655_2355_1_182 p)

private theorem ec45655_2355_1_275 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167 ec45655_2355_1_4 ec45655_2355_1_92 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167 ec45655_2355_1_4 ec45655_2355_1_120 ec45655_2355_1_92 ec45655_2355_1_183

private theorem ec45655_2355_1_321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec45655_2355_1_317 p u i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_317 p u i)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_317 p u i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2355_1_317 p u i))) (And (@LT.lt Real Real.instLT (ec45655_2355_1_317 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec45655_2355_1_317 p u i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2355_1_317 p u i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2355_1_317 p u i))) (@LE.le Real Real.instLE (ec45655_2355_1_317 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec45655_2355_1_317 p u i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec45655_2355_1_317 p u i)

private theorem ec45655_2355_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_279 p u i) ec45655_2355_1_130) (ec45655_2355_1_279 p u i) Bool.false (nat_lit 1) (nat_lit 8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec45655_2355_1_279 p u i) ec45655_2355_1_130 Bool.false (nat_lit 1) (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec45655_2355_1_115 Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))

private theorem ec45655_2355_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec45655_2355_1_216 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec45655_2355_1_205 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2355_1_216 p) (ec45655_2355_1_205 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2355_1_42 (ec45655_2355_1_205 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec45655_2355_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_32 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i)

private theorem ec45655_2355_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i)

private theorem ec45655_2355_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_32 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i)

private theorem ec45655_2355_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) ec45655_2355_1_10 (ec45655_2355_1_327 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) ec45655_2355_1_10 (ec45655_2355_1_279 p u i) (ec45655_2355_1_327 p u i) (ec45655_2355_1_392 p u i)

private theorem ec45655_2355_1_442 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2355_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138 (Nat.add ec45655_2355_1_95 ec45655_2355_1_119) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2355_1_71 (nat_lit 0) (ec45655_2355_1_38 ec45655_2355_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec45655_2355_1_156) (ec45655_2355_1_154 ec45655_2355_1_3 ec45655_2355_1_71 ec45655_2355_1_89 ec45655_2355_1_157) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_2355_1_156 ec45655_2355_1_95 ec45655_2355_1_119 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_2355_1_156 ec45655_2355_1_78 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_2355_1_156 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2355_1_42 (nat_lit 0) ec45655_2355_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec45655_2355_1_156) (ec45655_2355_1_152 (nat_lit 1) ec45655_2355_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_2355_1_236) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_2355_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec45655_2355_1_42) ec45655_2355_1_71 ec45655_2355_1_85 ec45655_2355_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_2355_1_156 ec45655_2355_1_42 ec45655_2355_1_56 (nat_lit 1000000) (ec45655_2355_1_154 (nat_lit 1) ec45655_2355_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_2355_1_236)) (ec45655_2355_1_152 ec45655_2355_1_3 ec45655_2355_1_71 ec45655_2355_1_89 ec45655_2355_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_2355_1_71 ec45655_2355_1_42 Bool.false (nat_lit 1000000) (nat_lit 0) ec45655_2355_1_36)))

private theorem ec45655_2355_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_26 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2355_1_71 (ec45655_2355_1_26 p) ec45655_2355_1_442 (ec45655_2355_1_88 p)

private theorem ec45655_2355_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_27 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_26 p) (ec45655_2355_1_27 p) (ec45655_2355_1_445 p) (ec45655_2355_1_69 p)

private theorem ec45655_2355_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_194 p u i) (ec45655_2355_1_216 p)) (ec45655_2355_1_301 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec45655_2355_1_194 p u i) (ec45655_2355_1_216 p) (ec45655_2355_1_209 p u i) (ec45655_2355_1_222 p ec45655_2355_1_42) (ec45655_2355_1_301 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u) (ec45655_2355_1_189 p i ec45655_2355_1_42) (ec45655_2355_1_106 u) (ec45655_2355_1_209 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_2355_1_165 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_2355_1_20 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec45655_2355_1_165 p i) ec45655_2355_1_42 (ec45655_2355_1_106 u) (ec45655_2355_1_106 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec45655_2355_1_106 u)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_2355_1_216 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec45655_2355_1_216 p) (ec45655_2355_1_209 p u i) ec45655_2355_1_42 (ec45655_2355_1_209 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec45655_2355_1_209 p u i)))

private theorem ec45655_2355_1_452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_25 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_132 p) (ec45655_2355_1_25 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_133 p) (ec45655_2355_1_132 p) ((ec45655_2355_1_52 p ec45655_2355_1_29 ((by decide +kernel))).2.1 (ec45655_2355_1_447 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec45655_2355_1_132 p) (ec45655_2355_1_133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec45655_2355_1_29))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec45655_2355_1_122 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1)

private theorem ec45655_2355_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_165 p i) (ec45655_2355_1_20 u)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ (ec45655_2355_1_178 p u i).1 ((ec45655_2355_1_142 p i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167 (Nat.add ec45655_2355_1_96 ec45655_2355_1_114) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2355_1_120 (nat_lit 0) (ec45655_2355_1_43 ec45655_2355_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec45655_2355_1_184) (ec45655_2355_1_188 ec45655_2355_1_4 ec45655_2355_1_120 ec45655_2355_1_92 ec45655_2355_1_183) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_2355_1_184 ec45655_2355_1_96 ec45655_2355_1_114 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_2355_1_184 ec45655_2355_1_74 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_2355_1_184 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2355_1_42 (nat_lit 0) ec45655_2355_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec45655_2355_1_184) (ec45655_2355_1_179 (nat_lit 1) ec45655_2355_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec45655_2355_1_275) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_2355_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) ec45655_2355_1_42) ec45655_2355_1_120 ec45655_2355_1_79 ec45655_2355_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_2355_1_184 ec45655_2355_1_42 ec45655_2355_1_64 (nat_lit 16) (ec45655_2355_1_188 (nat_lit 1) ec45655_2355_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec45655_2355_1_275)) (ec45655_2355_1_179 ec45655_2355_1_4 ec45655_2355_1_120 ec45655_2355_1_92 ec45655_2355_1_183) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_2355_1_120 ec45655_2355_1_42 Bool.false (nat_lit 16) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))) ((ec45655_2355_1_7 u).2.1 hu)

private theorem ec45655_2355_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2355_1_147 p).1 (ec45655_2355_1_452 p) ((ec45655_2355_1_104 p).1 (ec45655_2355_1_447 p))

private theorem ec45655_2355_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_163 p) u) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) ↦ (ec45655_2355_1_172 p u).1 (ec45655_2355_1_472 p) hu

private theorem ec45655_2355_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)

private theorem ec45655_2355_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)

private theorem ec45655_2355_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)

private theorem ec45655_2355_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)

private theorem ec45655_2355_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2355_1_483 p u i)

private theorem ec45655_2355_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) ec45655_2355_1_21 ec45655_2355_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec45655_2355_1_21) (Nat.mul n ec45655_2355_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_489 p u i ec45655_2355_1_21 ec45655_2355_1_292

private theorem ec45655_2355_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_220 (ec45655_2355_1_481 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_220 ec45655_2355_1_13 (ec45655_2355_1_481 p u i) (ec45655_2355_1_487 p u i)

private theorem ec45655_2355_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_220) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_220 ec45655_2355_1_13 (ec45655_2355_1_481 p u i) (ec45655_2355_1_487 p u i)

private theorem ec45655_2355_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec45655_2355_1_13) (Nat.mul (nat_lit 256) ec45655_2355_1_318) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_489 p u i ec45655_2355_1_13 ec45655_2355_1_318 (nat_lit 256) (ec45655_2355_1_505 p u i)

private theorem ec45655_2355_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2355_1_13)) (Nat.mul (nat_lit 6) ec45655_2355_1_319) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_498 p u i ec45655_2355_1_13 ec45655_2355_1_319 (nat_lit 6) (ec45655_2355_1_485 p u i ec45655_2355_1_220 ec45655_2355_1_13 (ec45655_2355_1_481 p u i) (ec45655_2355_1_487 p u i))

private theorem ec45655_2355_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_502 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_503 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_502 ec45655_2355_1_503) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_502 ec45655_2355_1_503

private theorem ec45655_2355_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (Nat.add ec45655_2355_1_502 ec45655_2355_1_503) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 82128) ec45655_2355_1_221 (Nat.add ec45655_2355_1_502 ec45655_2355_1_503)) Bool.true → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) (Nat.add ec45655_2355_1_502 ec45655_2355_1_503)

private theorem ec45655_2355_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_502 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_503 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_502 ec45655_2355_1_503) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_508 p u i Bool.true

private theorem ec45655_2355_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_502 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_503 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_502 ec45655_2355_1_503) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_510 p u i Bool.true

private theorem ec45655_2355_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_218 (ec45655_2355_1_155 p) (ec45655_2355_1_480 p u i) (ec45655_2355_1_504 p u i)

private theorem ec45655_2355_1_513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_155 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_218 (ec45655_2355_1_155 p) (ec45655_2355_1_480 p u i) (ec45655_2355_1_504 p u i)

private theorem ec45655_2355_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_218 (ec45655_2355_1_480 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_218 (ec45655_2355_1_155 p) (ec45655_2355_1_480 p u i) (ec45655_2355_1_504 p u i)

private theorem ec45655_2355_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) ec45655_2355_1_16 ec45655_2355_1_284 → @Eq Real ec45655_2355_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2355_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_324 ec45655_2355_1_284) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2355_1_13) ec45655_2355_1_16 ec45655_2355_1_324 ec45655_2355_1_284 (ec45655_2355_1_507 p u i)

private theorem ec45655_2355_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_162 p) ec45655_2355_1_240 → @Eq Real (ec45655_2355_1_155 p) (ec45655_2355_1_162 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_316 ec45655_2355_1_240) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i (ec45655_2355_1_155 p) (ec45655_2355_1_162 p) ec45655_2355_1_316 ec45655_2355_1_240 (ec45655_2355_1_513 p u i)

private theorem ec45655_2355_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_217 (ec45655_2355_1_479 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_217 ec45655_2355_1_22 (ec45655_2355_1_479 p u i) (ec45655_2355_1_514 p u i)

private theorem ec45655_2355_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_217) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_217 ec45655_2355_1_22 (ec45655_2355_1_479 p u i) (ec45655_2355_1_514 p u i)

private theorem ec45655_2355_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_217) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_217 ec45655_2355_1_22 (ec45655_2355_1_479 p u i) (ec45655_2355_1_514 p u i)

private theorem ec45655_2355_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_45 ec45655_2355_1_13) ec45655_2355_1_388 → @Eq Real ec45655_2355_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_45 ec45655_2355_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_314 ec45655_2355_1_388) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i ec45655_2355_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_45 ec45655_2355_1_13) ec45655_2355_1_314 ec45655_2355_1_388 (ec45655_2355_1_519 p u i)

private theorem ec45655_2355_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_50 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_214) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_214 (ec45655_2355_1_50 p) (ec45655_2355_1_477 p u i) (ec45655_2355_1_517 p u i)

private theorem ec45655_2355_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_214 (ec45655_2355_1_477 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_214 (ec45655_2355_1_50 p) (ec45655_2355_1_477 p u i) (ec45655_2355_1_517 p u i)

private theorem ec45655_2355_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_50 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_214) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_214 (ec45655_2355_1_50 p) (ec45655_2355_1_477 p u i) (ec45655_2355_1_517 p u i)

private theorem ec45655_2355_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_63 p) ec45655_2355_1_255 → @LE.le Real Real.instLE (ec45655_2355_1_50 p) (ec45655_2355_1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_311 ec45655_2355_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_490 p u i (ec45655_2355_1_50 p) (ec45655_2355_1_63 p) ec45655_2355_1_311 ec45655_2355_1_255 (ec45655_2355_1_521 p u i)

private theorem ec45655_2355_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) ec45655_2355_1_22 ec45655_2355_1_313 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_50 p) ec45655_2355_1_22) (Nat.add ec45655_2355_1_312 ec45655_2355_1_313) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_493 p u i (ec45655_2355_1_50 p) ec45655_2355_1_22 ec45655_2355_1_312 ec45655_2355_1_313 (ec45655_2355_1_523 p u i)

private theorem ec45655_2355_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_213) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_213 (ec45655_2355_1_146 p) (ec45655_2355_1_475 p u i) (ec45655_2355_1_522 p u i)

private theorem ec45655_2355_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_146 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_213) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_213 (ec45655_2355_1_146 p) (ec45655_2355_1_475 p u i) (ec45655_2355_1_522 p u i)

private theorem ec45655_2355_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_213 (ec45655_2355_1_475 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_213 (ec45655_2355_1_146 p) (ec45655_2355_1_475 p u i) (ec45655_2355_1_522 p u i)

private theorem ec45655_2355_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_155 p) ec45655_2355_1_315 → @Eq Real (ec45655_2355_1_146 p) (ec45655_2355_1_155 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_309 ec45655_2355_1_315) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i (ec45655_2355_1_146 p) (ec45655_2355_1_155 p) ec45655_2355_1_309 ec45655_2355_1_315 (ec45655_2355_1_527 p u i)

private theorem ec45655_2355_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_212 (ec45655_2355_1_474 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_212 (ec45655_2355_1_135 p) (ec45655_2355_1_474 p u i) (ec45655_2355_1_528 p u i)

private theorem ec45655_2355_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_212 (ec45655_2355_1_135 p) (ec45655_2355_1_474 p u i) (ec45655_2355_1_528 p u i)

private theorem ec45655_2355_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_135 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_212 (ec45655_2355_1_135 p) (ec45655_2355_1_474 p u i) (ec45655_2355_1_528 p u i)

private theorem ec45655_2355_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_146 p) ec45655_2355_1_310 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_135 p) (ec45655_2355_1_146 p)) (Nat.add ec45655_2355_1_306 ec45655_2355_1_310) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_493 p u i (ec45655_2355_1_135 p) (ec45655_2355_1_146 p) ec45655_2355_1_306 ec45655_2355_1_310 (ec45655_2355_1_531 p u i)

private theorem ec45655_2355_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_50 p) ec45655_2355_1_22) ec45655_2355_1_395 → @Eq Real (ec45655_2355_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_50 p) ec45655_2355_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_307 ec45655_2355_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i (ec45655_2355_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_50 p) ec45655_2355_1_22) ec45655_2355_1_307 ec45655_2355_1_395 (ec45655_2355_1_532 p u i)

private theorem ec45655_2355_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_210) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_210 (ec45655_2355_1_202 p) (ec45655_2355_1_471 p u i) (ec45655_2355_1_530 p u i)

private theorem ec45655_2355_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_210 (ec45655_2355_1_471 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_210 (ec45655_2355_1_202 p) (ec45655_2355_1_471 p u i) (ec45655_2355_1_530 p u i)

private theorem ec45655_2355_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_202 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_210) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_210 (ec45655_2355_1_202 p) (ec45655_2355_1_471 p u i) (ec45655_2355_1_530 p u i)

private theorem ec45655_2355_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_202 p))) ec45655_2355_1_303 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_488 p u i (ec45655_2355_1_202 p) ec45655_2355_1_303 (ec45655_2355_1_535 p u i)

private theorem ec45655_2355_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_135 p) (ec45655_2355_1_146 p)) ec45655_2355_1_385 → @Eq Real (ec45655_2355_1_202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_135 p) (ec45655_2355_1_146 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_305 ec45655_2355_1_385) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i (ec45655_2355_1_202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_135 p) (ec45655_2355_1_146 p)) ec45655_2355_1_305 ec45655_2355_1_385 (ec45655_2355_1_537 p u i)

private theorem ec45655_2355_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_54 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_208 (ec45655_2355_1_54 p i) (ec45655_2355_1_470 p u i) (ec45655_2355_1_536 p u i)

private theorem ec45655_2355_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_208 (ec45655_2355_1_470 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_208 (ec45655_2355_1_54 p i) (ec45655_2355_1_470 p u i) (ec45655_2355_1_536 p u i)

private theorem ec45655_2355_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_54 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_208 (ec45655_2355_1_54 p i) (ec45655_2355_1_470 p u i) (ec45655_2355_1_536 p u i)

private theorem ec45655_2355_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_207 p) ec45655_2355_1_290 → @Eq Real (ec45655_2355_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_202 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_303 ec45655_2355_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_202 p)) (ec45655_2355_1_207 p) ec45655_2355_1_303 ec45655_2355_1_290 (ec45655_2355_1_538 p u i)

private theorem ec45655_2355_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_146 p) (ec45655_2355_1_155 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_309 ec45655_2355_1_315) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_529 p u i (ec45655_2355_1_512 p u i)

private theorem ec45655_2355_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_309 ec45655_2355_1_315) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_544 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec45655_2355_1_143 p) (ec45655_2355_1_148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec45655_2355_1_100 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))

private theorem ec45655_2355_1_546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_50 p) ec45655_2355_1_22) (Nat.add ec45655_2355_1_312 ec45655_2355_1_313) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_525 p u i (ec45655_2355_1_518 p u i)

private theorem ec45655_2355_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_166 p i) ec45655_2355_1_237 → @Eq Real (ec45655_2355_1_166 p i) (ec45655_2355_1_54 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_302 ec45655_2355_1_237) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (ec45655_2355_1_54 p i) (ec45655_2355_1_166 p i) ec45655_2355_1_302 ec45655_2355_1_237 (ec45655_2355_1_540 p u i)

private theorem ec45655_2355_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_206 (ec45655_2355_1_468 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_206 (ec45655_2355_1_169 p i) (ec45655_2355_1_468 p u i) (ec45655_2355_1_541 p u i)

private theorem ec45655_2355_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_169 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_206 (ec45655_2355_1_169 p i) (ec45655_2355_1_468 p u i) (ec45655_2355_1_541 p u i)

private theorem ec45655_2355_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_169 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_206 (ec45655_2355_1_169 p i) (ec45655_2355_1_468 p u i) (ec45655_2355_1_541 p u i)

private theorem ec45655_2355_1_551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_394) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_394 Bool.false (nat_lit 255) (ec45655_2355_1_545 p u i)

private theorem ec45655_2355_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_54 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add (nat_lit 0) ec45655_2355_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_490 p u i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_54 p i) (nat_lit 0) ec45655_2355_1_299 (ec45655_2355_1_496 p u i) (ec45655_2355_1_542 p u i)

private theorem ec45655_2355_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add (nat_lit 0) ec45655_2355_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_552 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec45655_2355_1_12 p i)).1

private theorem ec45655_2355_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_173 p i) ec45655_2355_1_285 → @Eq Real (ec45655_2355_1_173 p i) (ec45655_2355_1_169 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_297 ec45655_2355_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (ec45655_2355_1_169 p i) (ec45655_2355_1_173 p i) ec45655_2355_1_297 ec45655_2355_1_285 (ec45655_2355_1_549 p u i)

private theorem ec45655_2355_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 1023)) ec45655_2355_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_304 Bool.false (nat_lit 1023) (ec45655_2355_1_553 p u i)

private theorem ec45655_2355_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_419 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_396 ec45655_2355_1_419) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_396 ec45655_2355_1_419 Bool.false Bool.false (ec45655_2355_1_551 p u i)

private theorem ec45655_2355_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_203 (ec45655_2355_1_467 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_203 ec45655_2355_1_21 (ec45655_2355_1_467 p u i) (ec45655_2355_1_548 p u i)

private theorem ec45655_2355_1_558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_203 ec45655_2355_1_21 (ec45655_2355_1_467 p u i) (ec45655_2355_1_548 p u i)

private theorem ec45655_2355_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_203 ec45655_2355_1_21 (ec45655_2355_1_467 p u i) (ec45655_2355_1_548 p u i)

private theorem ec45655_2355_1_560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2355_1_21)) (Nat.mul (nat_lit 6) ec45655_2355_1_291) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_498 p u i ec45655_2355_1_21 ec45655_2355_1_291 (nat_lit 6) (ec45655_2355_1_558 p u i)

private theorem ec45655_2355_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec45655_2355_1_21) (Nat.mul (nat_lit 2) ec45655_2355_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_500 p u i (nat_lit 2) (ec45655_2355_1_559 p u i)

private theorem ec45655_2355_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2355_1_21) (Nat.mul (nat_lit 3) ec45655_2355_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_500 p u i (nat_lit 3) (ec45655_2355_1_559 p u i)

private theorem ec45655_2355_1_563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec45655_2355_1_21) (Nat.mul (nat_lit 1) ec45655_2355_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_500 p u i (nat_lit 1) (ec45655_2355_1_559 p u i)

private theorem ec45655_2355_1_564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_199) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_199 (ec45655_2355_1_207 p) (ec45655_2355_1_466 p u i) (ec45655_2355_1_557 p u i)

private theorem ec45655_2355_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_199 (ec45655_2355_1_466 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_199 (ec45655_2355_1_207 p) (ec45655_2355_1_466 p u i) (ec45655_2355_1_557 p u i)

private theorem ec45655_2355_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_207 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_199) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_199 (ec45655_2355_1_207 p) (ec45655_2355_1_466 p u i) (ec45655_2355_1_557 p u i)

private theorem ec45655_2355_1_567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_16) ec45655_2355_1_283 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_37 ec45655_2355_1_16)) (Nat.add ec45655_2355_1_293 ec45655_2355_1_283) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_492 p u i ec45655_2355_1_37 ec45655_2355_1_16 ec45655_2355_1_293 ec45655_2355_1_283 (ec45655_2355_1_560 p u i)

private theorem ec45655_2355_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) ec45655_2355_1_13 ec45655_2355_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_45 ec45655_2355_1_13) (Nat.add ec45655_2355_1_298 ec45655_2355_1_318) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_493 p u i ec45655_2355_1_45 ec45655_2355_1_13 ec45655_2355_1_298 ec45655_2355_1_318 (ec45655_2355_1_563 p u i)

private theorem ec45655_2355_1_569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_219 p) ec45655_2355_1_276 → @Eq Real (ec45655_2355_1_219 p) (ec45655_2355_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_289 ec45655_2355_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (ec45655_2355_1_207 p) (ec45655_2355_1_219 p) ec45655_2355_1_289 ec45655_2355_1_276 (ec45655_2355_1_566 p u i)

private theorem ec45655_2355_1_570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_44 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_198 (ec45655_2355_1_44 u) (ec45655_2355_1_465 p u i) (ec45655_2355_1_565 p u i)

private theorem ec45655_2355_1_571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_198 (ec45655_2355_1_465 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_198 (ec45655_2355_1_44 u) (ec45655_2355_1_465 p u i) (ec45655_2355_1_565 p u i)

private theorem ec45655_2355_1_572 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_44 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_198 (ec45655_2355_1_44 u) (ec45655_2355_1_465 p u i) (ec45655_2355_1_565 p u i)

private theorem ec45655_2355_1_573 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_135 p) (ec45655_2355_1_146 p)) (Nat.add ec45655_2355_1_306 ec45655_2355_1_310) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_533 p u i (ec45655_2355_1_526 p u i)

private theorem ec45655_2355_1_574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_173 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_197) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_197 (ec45655_2355_1_173 p i) (ec45655_2355_1_464 p u i) (ec45655_2355_1_571 p u i)

private theorem ec45655_2355_1_575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_197 (ec45655_2355_1_464 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_197 (ec45655_2355_1_173 p i) (ec45655_2355_1_464 p u i) (ec45655_2355_1_571 p u i)

private theorem ec45655_2355_1_576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_173 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_197) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_197 (ec45655_2355_1_173 p i) (ec45655_2355_1_464 p u i) (ec45655_2355_1_571 p u i)

private theorem ec45655_2355_1_577 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_45 ec45655_2355_1_13) (Nat.add ec45655_2355_1_298 ec45655_2355_1_318) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_568 p u i (ec45655_2355_1_505 p u i)

private theorem ec45655_2355_1_578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_44 u)) ec45655_2355_1_287 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_173 p i) (ec45655_2355_1_44 u))) (Nat.add ec45655_2355_1_286 ec45655_2355_1_287) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_492 p u i (ec45655_2355_1_173 p i) (ec45655_2355_1_44 u) ec45655_2355_1_286 ec45655_2355_1_287 (ec45655_2355_1_574 p u i)

private theorem ec45655_2355_1_579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_195) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_195 ec45655_2355_1_16 (ec45655_2355_1_462 p u i) (ec45655_2355_1_575 p u i)

private theorem ec45655_2355_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_195 (ec45655_2355_1_462 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_195 ec45655_2355_1_16 (ec45655_2355_1_462 p u i) (ec45655_2355_1_575 p u i)

private theorem ec45655_2355_1_581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_195) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_195 ec45655_2355_1_16 (ec45655_2355_1_462 p u i) (ec45655_2355_1_575 p u i)

private theorem ec45655_2355_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_192 (ec45655_2355_1_458 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_192 ec45655_2355_1_14 (ec45655_2355_1_458 p u i) (ec45655_2355_1_580 p u i)

private theorem ec45655_2355_1_583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_192 ec45655_2355_1_14 (ec45655_2355_1_458 p u i) (ec45655_2355_1_580 p u i)

private theorem ec45655_2355_1_584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_192 ec45655_2355_1_14 (ec45655_2355_1_458 p u i) (ec45655_2355_1_580 p u i)

private theorem ec45655_2355_1_585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) ec45655_2355_1_86 ec45655_2355_1_262 → @Eq Real ec45655_2355_1_86 ec45655_2355_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_280 ec45655_2355_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i ec45655_2355_1_14 ec45655_2355_1_86 ec45655_2355_1_280 ec45655_2355_1_262 (ec45655_2355_1_584 p u i)

private theorem ec45655_2355_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_190) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_190 ec45655_2355_1_19 (ec45655_2355_1_457 p u i) (ec45655_2355_1_582 p u i)

private theorem ec45655_2355_1_587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_190 (ec45655_2355_1_457 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_190 ec45655_2355_1_19 (ec45655_2355_1_457 p u i) (ec45655_2355_1_582 p u i)

private theorem ec45655_2355_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_190) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_190 ec45655_2355_1_19 (ec45655_2355_1_457 p u i) (ec45655_2355_1_582 p u i)

private theorem ec45655_2355_1_589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_19)) ec45655_2355_1_278 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_488 p u i ec45655_2355_1_19 ec45655_2355_1_278 (ec45655_2355_1_586 p u i)

private theorem ec45655_2355_1_590 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2355_1_21) ec45655_2355_1_295 → @Eq Real ec45655_2355_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2355_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_277 ec45655_2355_1_295) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i ec45655_2355_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2355_1_21) ec45655_2355_1_277 ec45655_2355_1_295 (ec45655_2355_1_588 p u i)

private theorem ec45655_2355_1_591 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_50 p) ec45655_2355_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_307 ec45655_2355_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_534 p u i (ec45655_2355_1_546 p u i)

private theorem ec45655_2355_1_592 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_177 (ec45655_2355_1_456 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_177 (ec45655_2355_1_219 p) (ec45655_2355_1_456 p u i) (ec45655_2355_1_587 p u i)

private theorem ec45655_2355_1_593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_219 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_177 (ec45655_2355_1_219 p) (ec45655_2355_1_456 p u i) (ec45655_2355_1_587 p u i)

private theorem ec45655_2355_1_594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_219 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_177 (ec45655_2355_1_219 p) (ec45655_2355_1_456 p u i) (ec45655_2355_1_587 p u i)

private theorem ec45655_2355_1_595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_307 ec45655_2355_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_591 p u i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2355_1_123 p) (ec45655_2355_1_26 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2355_1_70 (ec45655_2355_1_26 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))) ((by decide +kernel))).1 (ec45655_2355_1_445 p))

private theorem ec45655_2355_1_596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real ec45655_2355_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2355_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_324 ec45655_2355_1_284) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_515 p u i (ec45655_2355_1_579 p u i)

private theorem ec45655_2355_1_597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_324 ec45655_2355_1_284) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_596 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec45655_2355_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) ec45655_2355_1_15 ec45655_2355_1_269 → @Eq Real ec45655_2355_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_278 ec45655_2355_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_19) ec45655_2355_1_15 ec45655_2355_1_278 ec45655_2355_1_269 (ec45655_2355_1_589 p u i)

private theorem ec45655_2355_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_176 (ec45655_2355_1_454 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_176 (ec45655_2355_1_196 p u i) (ec45655_2355_1_454 p u i) (ec45655_2355_1_592 p u i)

private theorem ec45655_2355_1_600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_196 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_176 (ec45655_2355_1_196 p u i) (ec45655_2355_1_454 p u i) (ec45655_2355_1_592 p u i)

private theorem ec45655_2355_1_601 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_196 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_176 (ec45655_2355_1_196 p u i) (ec45655_2355_1_454 p u i) (ec45655_2355_1_592 p u i)

private theorem ec45655_2355_1_602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_416) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_416 Bool.false (nat_lit 255) (ec45655_2355_1_595 p u i)

private theorem ec45655_2355_1_603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_380) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_380 Bool.false (nat_lit 255) (ec45655_2355_1_597 p u i)

private theorem ec45655_2355_1_604 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real ec45655_2355_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_45 ec45655_2355_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_314 ec45655_2355_1_388) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_520 p u i (ec45655_2355_1_577 p u i)

private theorem ec45655_2355_1_605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_314 ec45655_2355_1_388) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_604 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec45655_2355_1_606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_219 p)) ec45655_2355_1_274 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_196 p u i) (ec45655_2355_1_219 p))) (Nat.add ec45655_2355_1_272 ec45655_2355_1_274) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_492 p u i (ec45655_2355_1_196 p u i) (ec45655_2355_1_219 p) ec45655_2355_1_272 ec45655_2355_1_274 (ec45655_2355_1_601 p u i)

private theorem ec45655_2355_1_607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_418 ec45655_2355_1_410) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_418 ec45655_2355_1_410 Bool.false Bool.false (ec45655_2355_1_602 p u i)

private theorem ec45655_2355_1_608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_174 ec45655_2355_1_15 (ec45655_2355_1_453 p u i) (ec45655_2355_1_599 p u i)

private theorem ec45655_2355_1_609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_174 ec45655_2355_1_15 (ec45655_2355_1_453 p u i) (ec45655_2355_1_599 p u i)

private theorem ec45655_2355_1_610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_174 (ec45655_2355_1_453 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_174 ec45655_2355_1_15 (ec45655_2355_1_453 p u i) (ec45655_2355_1_599 p u i)

private theorem ec45655_2355_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_425 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_381 ec45655_2355_1_425) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_381 ec45655_2355_1_425 Bool.false Bool.false (ec45655_2355_1_603 p u i)

private theorem ec45655_2355_1_612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_417 Bool.false (nat_lit 255) (ec45655_2355_1_605 p u i)

private theorem ec45655_2355_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_282 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_168) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_168 (ec45655_2355_1_282 p u i) (ec45655_2355_1_448 p u i) (ec45655_2355_1_610 p u i)

private theorem ec45655_2355_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_168 (ec45655_2355_1_448 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_168 (ec45655_2355_1_282 p u i) (ec45655_2355_1_448 p u i) (ec45655_2355_1_610 p u i)

private theorem ec45655_2355_1_615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_282 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_168) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_168 (ec45655_2355_1_282 p u i) (ec45655_2355_1_448 p u i) (ec45655_2355_1_610 p u i)

private theorem ec45655_2355_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_15) ec45655_2355_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_282 p u i) ec45655_2355_1_15)) (Nat.add ec45655_2355_1_267 ec45655_2355_1_270) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_492 p u i (ec45655_2355_1_282 p u i) ec45655_2355_1_15 ec45655_2355_1_267 ec45655_2355_1_270 (ec45655_2355_1_613 p u i)

private theorem ec45655_2355_1_617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_160 (ec45655_2355_1_140 p) (ec45655_2355_1_443 p u i) (ec45655_2355_1_614 p u i)

private theorem ec45655_2355_1_618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_160 (ec45655_2355_1_140 p) (ec45655_2355_1_443 p u i) (ec45655_2355_1_614 p u i)

private theorem ec45655_2355_1_619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_160 (ec45655_2355_1_443 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_160 (ec45655_2355_1_140 p) (ec45655_2355_1_443 p u i) (ec45655_2355_1_614 p u i)

private theorem ec45655_2355_1_620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_153) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_153 ec45655_2355_1_86 (ec45655_2355_1_440 p u i) (ec45655_2355_1_619 p u i)

private theorem ec45655_2355_1_621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_153 (ec45655_2355_1_440 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_153 ec45655_2355_1_86 (ec45655_2355_1_440 p u i) (ec45655_2355_1_619 p u i)

private theorem ec45655_2355_1_622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_153) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_153 ec45655_2355_1_86 (ec45655_2355_1_440 p u i) (ec45655_2355_1_619 p u i)

private theorem ec45655_2355_1_623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_202 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_303 ec45655_2355_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_543 p u i (ec45655_2355_1_564 p u i)

private theorem ec45655_2355_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_303 ec45655_2355_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_623 p u i (ec45655_2355_1_204 p).1

private theorem ec45655_2355_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_50 p) ec45655_2355_1_312 → @LE.le Real Real.instLE ec45655_2355_1_86 (ec45655_2355_1_50 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_263 ec45655_2355_1_312) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_490 p u i ec45655_2355_1_86 (ec45655_2355_1_50 p) ec45655_2355_1_263 ec45655_2355_1_312 (ec45655_2355_1_622 p u i)

private theorem ec45655_2355_1_626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_378) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_378 Bool.false (nat_lit 255) (ec45655_2355_1_624 p u i)

private theorem ec45655_2355_1_627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_49 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_149) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_149 (ec45655_2355_1_49 p) (ec45655_2355_1_436 p u i) (ec45655_2355_1_621 p u i)

private theorem ec45655_2355_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_149 (ec45655_2355_1_436 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_149 (ec45655_2355_1_49 p) (ec45655_2355_1_436 p u i) (ec45655_2355_1_621 p u i)

private theorem ec45655_2355_1_629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_49 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_149) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_149 (ec45655_2355_1_49 p) (ec45655_2355_1_436 p u i) (ec45655_2355_1_621 p u i)

private theorem ec45655_2355_1_630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_135 p) (ec45655_2355_1_146 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_305 ec45655_2355_1_385) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_539 p u i (ec45655_2355_1_573 p u i)

private theorem ec45655_2355_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) ec45655_2355_1_17 ec45655_2355_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_49 p) ec45655_2355_1_17) (Nat.add ec45655_2355_1_260 ec45655_2355_1_258) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_493 p u i (ec45655_2355_1_49 p) ec45655_2355_1_17 ec45655_2355_1_260 ec45655_2355_1_258 (ec45655_2355_1_629 p u i)

private theorem ec45655_2355_1_632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_308 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_379 ec45655_2355_1_308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_379 ec45655_2355_1_308 Bool.false Bool.false (ec45655_2355_1_626 p u i)

private theorem ec45655_2355_1_633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_140 p)) ec45655_2355_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_49 p) (ec45655_2355_1_140 p))) (Nat.add ec45655_2355_1_261 ec45655_2355_1_265) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_492 p u i (ec45655_2355_1_49 p) (ec45655_2355_1_140 p) ec45655_2355_1_261 ec45655_2355_1_265 (ec45655_2355_1_627 p u i)

private theorem ec45655_2355_1_634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_144) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_144 ec45655_2355_1_17 (ec45655_2355_1_435 p u i) (ec45655_2355_1_628 p u i)

private theorem ec45655_2355_1_635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_144) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_144 ec45655_2355_1_17 (ec45655_2355_1_435 p u i) (ec45655_2355_1_628 p u i)

private theorem ec45655_2355_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_144 (ec45655_2355_1_435 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_144 ec45655_2355_1_17 (ec45655_2355_1_435 p u i) (ec45655_2355_1_628 p u i)

private theorem ec45655_2355_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec45655_2355_1_21) ec45655_2355_1_296 → @Eq Real ec45655_2355_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec45655_2355_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_257 ec45655_2355_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i ec45655_2355_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec45655_2355_1_21) ec45655_2355_1_257 ec45655_2355_1_296 (ec45655_2355_1_634 p u i)

private theorem ec45655_2355_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_63 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_141 (ec45655_2355_1_63 p) (ec45655_2355_1_433 p u i) (ec45655_2355_1_636 p u i)

private theorem ec45655_2355_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_141 (ec45655_2355_1_433 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_141 (ec45655_2355_1_63 p) (ec45655_2355_1_433 p u i) (ec45655_2355_1_636 p u i)

private theorem ec45655_2355_1_640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_63 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_141 (ec45655_2355_1_63 p) (ec45655_2355_1_433 p u i) (ec45655_2355_1_636 p u i)

private theorem ec45655_2355_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec45655_2355_1_63 p))) (Nat.mul (nat_lit 3) ec45655_2355_1_256) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_498 p u i (ec45655_2355_1_63 p) ec45655_2355_1_256 (nat_lit 3) (ec45655_2355_1_638 p u i)

private theorem ec45655_2355_1_642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_131 p) ec45655_2355_1_242 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_63 p) (ec45655_2355_1_131 p)) (Nat.add ec45655_2355_1_255 ec45655_2355_1_242) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_493 p u i (ec45655_2355_1_63 p) (ec45655_2355_1_131 p) ec45655_2355_1_255 ec45655_2355_1_242 (ec45655_2355_1_640 p u i)

private theorem ec45655_2355_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_322 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_136) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_136 (ec45655_2355_1_322 p u i) (ec45655_2355_1_428 p u i) (ec45655_2355_1_639 p u i)

private theorem ec45655_2355_1_644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_136 (ec45655_2355_1_428 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_136 (ec45655_2355_1_322 p u i) (ec45655_2355_1_428 p u i) (ec45655_2355_1_639 p u i)

private theorem ec45655_2355_1_645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_322 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_136) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_136 (ec45655_2355_1_322 p u i) (ec45655_2355_1_428 p u i) (ec45655_2355_1_639 p u i)

private theorem ec45655_2355_1_646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_173 p i) (ec45655_2355_1_169 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_297 ec45655_2355_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_554 p u i (ec45655_2355_1_576 p u i)

private theorem ec45655_2355_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_297 ec45655_2355_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_646 p u i (ec45655_2355_1_142 p i).2.1

private theorem ec45655_2355_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_140 p) ec45655_2355_1_264 → @Eq Real (ec45655_2355_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec45655_2355_1_63 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_259 ec45655_2355_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec45655_2355_1_63 p)) (ec45655_2355_1_140 p) ec45655_2355_1_259 ec45655_2355_1_264 (ec45655_2355_1_641 p u i)

private theorem ec45655_2355_1_649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_326 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_128) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_128 (ec45655_2355_1_326 p u i) (ec45655_2355_1_407 p u i) (ec45655_2355_1_644 p u i)

private theorem ec45655_2355_1_650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_128 (ec45655_2355_1_407 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_128 (ec45655_2355_1_326 p u i) (ec45655_2355_1_407 p u i) (ec45655_2355_1_644 p u i)

private theorem ec45655_2355_1_651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_326 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_128) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_128 (ec45655_2355_1_326 p u i) (ec45655_2355_1_407 p u i) (ec45655_2355_1_644 p u i)

private theorem ec45655_2355_1_652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_376) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_376 Bool.false (nat_lit 255) (ec45655_2355_1_647 p u i)

private theorem ec45655_2355_1_653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_121 (ec45655_2355_1_403 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_121 (ec45655_2355_1_2 u) (ec45655_2355_1_403 p u i) (ec45655_2355_1_650 p u i)

private theorem ec45655_2355_1_654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_2 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_121 (ec45655_2355_1_2 u) (ec45655_2355_1_403 p u i) (ec45655_2355_1_650 p u i)

private theorem ec45655_2355_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_2 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_121 (ec45655_2355_1_2 u) (ec45655_2355_1_403 p u i) (ec45655_2355_1_650 p u i)

private theorem ec45655_2355_1_656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_322 p u i)) ec45655_2355_1_253 → @Eq Real (ec45655_2355_1_326 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_322 p u i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_252 ec45655_2355_1_253) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i (ec45655_2355_1_326 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_322 p u i)) ec45655_2355_1_252 ec45655_2355_1_253 (ec45655_2355_1_649 p u i)

private theorem ec45655_2355_1_657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_354 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_377 ec45655_2355_1_354) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_377 ec45655_2355_1_354 Bool.false Bool.false (ec45655_2355_1_652 p u i)

private theorem ec45655_2355_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_2 u))) ec45655_2355_1_250 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_488 p u i (ec45655_2355_1_2 u) ec45655_2355_1_250 (ec45655_2355_1_655 p u i)

private theorem ec45655_2355_1_659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_171 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_107 (ec45655_2355_1_171 p) (ec45655_2355_1_384 p u i) (ec45655_2355_1_653 p u i)

private theorem ec45655_2355_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_107 (ec45655_2355_1_171 p) (ec45655_2355_1_384 p u i) (ec45655_2355_1_653 p u i)

private theorem ec45655_2355_1_661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_107 (ec45655_2355_1_384 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_107 (ec45655_2355_1_171 p) (ec45655_2355_1_384 p u i) (ec45655_2355_1_653 p u i)

private theorem ec45655_2355_1_662 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_44 u) ec45655_2355_1_288 → @Eq Real (ec45655_2355_1_44 u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_2 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_250 ec45655_2355_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_2 u)) (ec45655_2355_1_44 u) ec45655_2355_1_250 ec45655_2355_1_288 (ec45655_2355_1_658 p u i)

private theorem ec45655_2355_1_663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_2 u)) ec45655_2355_1_249 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_171 p) (ec45655_2355_1_2 u))) (Nat.add ec45655_2355_1_247 ec45655_2355_1_249) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_492 p u i (ec45655_2355_1_171 p) (ec45655_2355_1_2 u) ec45655_2355_1_247 ec45655_2355_1_249 (ec45655_2355_1_660 p u i)

private theorem ec45655_2355_1_664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_191 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_103 (ec45655_2355_1_191 p u) (ec45655_2355_1_349 p i) (ec45655_2355_1_661 p u i)

private theorem ec45655_2355_1_665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_103 (ec45655_2355_1_349 p i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_103 (ec45655_2355_1_191 p u) (ec45655_2355_1_349 p i) (ec45655_2355_1_661 p u i)

private theorem ec45655_2355_1_666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_191 p u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_103 (ec45655_2355_1_191 p u) (ec45655_2355_1_349 p i) (ec45655_2355_1_661 p u i)

private theorem ec45655_2355_1_667 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE ec45655_2355_1_86 (ec45655_2355_1_50 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_263 ec45655_2355_1_312) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_625 p u i (ec45655_2355_1_523 p u i)

private theorem ec45655_2355_1_668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_37 ec45655_2355_1_16)) (Nat.add ec45655_2355_1_293 ec45655_2355_1_283) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_567 p u i (ec45655_2355_1_581 p u i)

private theorem ec45655_2355_1_669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_263 ec45655_2355_1_312) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_667 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec45655_2355_1_71 (ec45655_2355_1_26 p) (ec45655_2355_1_88 p) ec45655_2355_1_442)

private theorem ec45655_2355_1_670 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_173 p i) (ec45655_2355_1_44 u))) (Nat.add ec45655_2355_1_286 ec45655_2355_1_287) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_578 p u i (ec45655_2355_1_570 p u i)

private theorem ec45655_2355_1_671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_99) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_99 (ec45655_2355_1_131 p) (ec45655_2355_1_335 p i) (ec45655_2355_1_665 p u i)

private theorem ec45655_2355_1_672 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_131 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_99) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_99 (ec45655_2355_1_131 p) (ec45655_2355_1_335 p i) (ec45655_2355_1_665 p u i)

private theorem ec45655_2355_1_673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_99 (ec45655_2355_1_335 p i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_99 (ec45655_2355_1_131 p) (ec45655_2355_1_335 p i) (ec45655_2355_1_665 p u i)

private theorem ec45655_2355_1_674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_326 p u i) ec45655_2355_1_251 → @LT.lt Real Real.instLT (ec45655_2355_1_191 p u) (ec45655_2355_1_326 p u i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_245 ec45655_2355_1_251) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_494 p u i (ec45655_2355_1_191 p u) (ec45655_2355_1_326 p u i) ec45655_2355_1_245 ec45655_2355_1_251 (ec45655_2355_1_666 p u i)

private theorem ec45655_2355_1_675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) ec45655_2355_1_14 ec45655_2355_1_281 → @Eq Real ec45655_2355_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_37 ec45655_2355_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_375 ec45655_2355_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_37 ec45655_2355_1_16) ec45655_2355_1_14 ec45655_2355_1_375 ec45655_2355_1_281 (ec45655_2355_1_668 p u i)

private theorem ec45655_2355_1_676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_370) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_370 Bool.false (nat_lit 255) (ec45655_2355_1_669 p u i)

private theorem ec45655_2355_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_196 p u i) ec45655_2355_1_271 → @Eq Real (ec45655_2355_1_196 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_173 p i) (ec45655_2355_1_44 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_371 ec45655_2355_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_173 p i) (ec45655_2355_1_44 u)) (ec45655_2355_1_196 p u i) ec45655_2355_1_371 ec45655_2355_1_271 (ec45655_2355_1_670 p u i)

private theorem ec45655_2355_1_678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_91 (ec45655_2355_1_300 p i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_91 (ec45655_2355_1_162 p) (ec45655_2355_1_300 p i) (ec45655_2355_1_673 p u i)

private theorem ec45655_2355_1_679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_91 (ec45655_2355_1_162 p) (ec45655_2355_1_300 p i) (ec45655_2355_1_673 p u i)

private theorem ec45655_2355_1_680 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_91 (ec45655_2355_1_162 p) (ec45655_2355_1_300 p i) (ec45655_2355_1_673 p u i)

private theorem ec45655_2355_1_681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_68 p ec45655_2355_1_17) ec45655_2355_1_343 → @Eq Real (ec45655_2355_1_131 p) (ec45655_2355_1_68 p ec45655_2355_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_244 ec45655_2355_1_343) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i (ec45655_2355_1_131 p) (ec45655_2355_1_68 p ec45655_2355_1_17) ec45655_2355_1_244 ec45655_2355_1_343 (ec45655_2355_1_672 p u i)

private theorem ec45655_2355_1_682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_368 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_373 ec45655_2355_1_368) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_373 ec45655_2355_1_368 Bool.false Bool.false (ec45655_2355_1_676 p u i)

private theorem ec45655_2355_1_683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_76 (ec45655_2355_1_243 p i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_76 (ec45655_2355_1_166 p i) (ec45655_2355_1_243 p i) (ec45655_2355_1_678 p u i)

private theorem ec45655_2355_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_166 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_76 (ec45655_2355_1_166 p i) (ec45655_2355_1_243 p i) (ec45655_2355_1_678 p u i)

private theorem ec45655_2355_1_685 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_166 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_76 (ec45655_2355_1_166 p i) (ec45655_2355_1_243 p i) (ec45655_2355_1_678 p u i)

private theorem ec45655_2355_1_686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real ec45655_2355_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2355_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_277 ec45655_2355_1_295) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_590 p u i (ec45655_2355_1_562 p u i)

private theorem ec45655_2355_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_277 ec45655_2355_1_295) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_686 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel)))

private theorem ec45655_2355_1_688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_63 p) (ec45655_2355_1_131 p)) ec45655_2355_1_338 → @Eq Real (ec45655_2355_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_63 p) (ec45655_2355_1_131 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_241 ec45655_2355_1_338) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_491 p u i (ec45655_2355_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_63 p) (ec45655_2355_1_131 p)) ec45655_2355_1_241 ec45655_2355_1_338 (ec45655_2355_1_679 p u i)

private theorem ec45655_2355_1_689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (ec45655_2355_1_50 p) (ec45655_2355_1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_311 ec45655_2355_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_524 p u i (ec45655_2355_1_640 p u i)

private theorem ec45655_2355_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_110 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_59) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_59 (ec45655_2355_1_110 p i) (ec45655_2355_1_211 p i) (ec45655_2355_1_683 p u i)

private theorem ec45655_2355_1_691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_59 (ec45655_2355_1_211 p i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_59 (ec45655_2355_1_110 p i) (ec45655_2355_1_211 p i) (ec45655_2355_1_683 p u i)

private theorem ec45655_2355_1_692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_110 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_59) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_59 (ec45655_2355_1_110 p i) (ec45655_2355_1_211 p i) (ec45655_2355_1_683 p u i)

private theorem ec45655_2355_1_693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_110 p i) ec45655_2355_1_233 → @Eq Real (ec45655_2355_1_110 p i) (ec45655_2355_1_166 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_239 ec45655_2355_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (ec45655_2355_1_166 p i) (ec45655_2355_1_110 p i) ec45655_2355_1_239 ec45655_2355_1_233 (ec45655_2355_1_685 p u i)

private theorem ec45655_2355_1_694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_311 ec45655_2355_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_689 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec45655_2355_1_26 p) (ec45655_2355_1_27 p) (ec45655_2355_1_69 p) (ec45655_2355_1_445 p))

private theorem ec45655_2355_1_695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_372) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_372 Bool.false (nat_lit 255) (ec45655_2355_1_687 p u i)

private theorem ec45655_2355_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_28) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_28 ec45655_2355_1_127 (ec45655_2355_1_161 p i) (ec45655_2355_1_691 p u i)

private theorem ec45655_2355_1_697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_28 (ec45655_2355_1_161 p i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_28 ec45655_2355_1_127 (ec45655_2355_1_161 p i) (ec45655_2355_1_691 p u i)

private theorem ec45655_2355_1_698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_28) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_28 ec45655_2355_1_127 (ec45655_2355_1_161 p i) (ec45655_2355_1_691 p u i)

private theorem ec45655_2355_1_699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec45655_2355_1_110 p i))) (Nat.mul (nat_lit 4) ec45655_2355_1_234) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_498 p u i (ec45655_2355_1_110 p i) ec45655_2355_1_234 (nat_lit 4) (ec45655_2355_1_690 p u i)

private theorem ec45655_2355_1_700 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_219 p) (ec45655_2355_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_289 ec45655_2355_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_569 p u i (ec45655_2355_1_594 p u i)

private theorem ec45655_2355_1_701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 511)) ec45655_2355_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_366 Bool.false (nat_lit 511) (ec45655_2355_1_694 p u i)

private theorem ec45655_2355_1_702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_289 ec45655_2355_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_700 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec45655_2355_1_216 p) (ec45655_2355_1_205 p) (ec45655_2355_1_340 p))

private theorem ec45655_2355_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_396 ec45655_2355_1_419) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_556 p u i (ec45655_2355_1_612 p u i)

private theorem ec45655_2355_1_704 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_109 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 ec45655_2355_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i ec45655_2355_1_8 (ec45655_2355_1_109 p i) ec45655_2355_1_90 (ec45655_2355_1_697 p u i)

private theorem ec45655_2355_1_705 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i) ec45655_2355_1_8 ec45655_2355_1_90 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_486 p u i ec45655_2355_1_8 (ec45655_2355_1_109 p i) ec45655_2355_1_90 (ec45655_2355_1_697 p u i)

private theorem ec45655_2355_1_706 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (ec45655_2355_1_109 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 ec45655_2355_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i ec45655_2355_1_8 (ec45655_2355_1_109 p i) ec45655_2355_1_90 (ec45655_2355_1_697 p u i)

private theorem ec45655_2355_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec45655_2355_1_127)) (Nat.mul (nat_lit 594) ec45655_2355_1_231) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_498 p u i ec45655_2355_1_127 ec45655_2355_1_231 (nat_lit 594) (ec45655_2355_1_698 p u i)

private theorem ec45655_2355_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_109 p i) ec45655_2355_1_227 → @Eq Real (ec45655_2355_1_109 p i) (ec45655_2355_1_124 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_238 ec45655_2355_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (ec45655_2355_1_124 p i) (ec45655_2355_1_109 p i) ec45655_2355_1_238 ec45655_2355_1_227 (ec45655_2355_1_699 p u i)

private theorem ec45655_2355_1_709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_367) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_367 Bool.false (nat_lit 255) (ec45655_2355_1_702 p u i)

private theorem ec45655_2355_1_710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_432 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_434 ec45655_2355_1_432) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_434 ec45655_2355_1_432 Bool.false Bool.false (ec45655_2355_1_703 p u i)

private theorem ec45655_2355_1_711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) ec45655_2355_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_484 p u i (nat_lit 1) ec45655_2355_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82128)) (ec45655_2355_1_705 p u i)

private theorem ec45655_2355_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_485 p u i (nat_lit 1) ec45655_2355_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82128)) (ec45655_2355_1_705 p u i)

private theorem ec45655_2355_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_169 p i) ec45655_2355_1_294 → @Eq Real (ec45655_2355_1_169 p i) (ec45655_2355_1_109 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_228 ec45655_2355_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (ec45655_2355_1_109 p i) (ec45655_2355_1_169 p i) ec45655_2355_1_228 ec45655_2355_1_294 (ec45655_2355_1_704 p u i)

private theorem ec45655_2355_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec45655_2355_1_13) ec45655_2355_1_325 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec45655_2355_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec45655_2355_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_235 ec45655_2355_1_325) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_490 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec45655_2355_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec45655_2355_1_13) ec45655_2355_1_235 ec45655_2355_1_325 (ec45655_2355_1_707 p u i)

private theorem ec45655_2355_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_374 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_369 ec45655_2355_1_374) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_369 ec45655_2355_1_374 Bool.false Bool.false (ec45655_2355_1_709 p u i)

private theorem ec45655_2355_1_716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_155 p) (ec45655_2355_1_162 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_316 ec45655_2355_1_240) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_516 p u i (ec45655_2355_1_680 p u i)

private theorem ec45655_2355_1_717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) ec45655_2355_1_127 ec45655_2355_1_230 → @Eq Real ec45655_2355_1_127 ec45655_2355_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_226 ec45655_2355_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i ec45655_2355_1_42 ec45655_2355_1_127 ec45655_2355_1_226 ec45655_2355_1_230 (ec45655_2355_1_712 p u i)

private theorem ec45655_2355_1_718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_316 ec45655_2355_1_240) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_716 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec45655_2355_1_148 p) (ec45655_2355_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec45655_2355_1_27 p) (ec45655_2355_1_105 p) (ec45655_2355_1_126 p) (ec45655_2355_1_148 p) (ec45655_2355_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec45655_2355_1_93 p (ec45655_2355_1_105 p)) (ec45655_2355_1_148 p) (ec45655_2355_1_186 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec45655_2355_1_27 p) (ec45655_2355_1_105 p) (ec45655_2355_1_112 p) (ec45655_2355_1_150 p) (ec45655_2355_1_186 p) (ec45655_2355_1_46 p) (ec45655_2355_1_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec45655_2355_1_27 p) ec45655_2355_1_42 (ec45655_2355_1_150 p) (ec45655_2355_1_150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec45655_2355_1_150 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec45655_2355_1_105 p) (ec45655_2355_1_27 p) (ec45655_2355_1_150 p) (ec45655_2355_1_112 p) (ec45655_2355_1_186 p) (ec45655_2355_1_111 p) (ec45655_2355_1_46 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec45655_2355_1_27 p) (ec45655_2355_1_150 p) ec45655_2355_1_42 (ec45655_2355_1_150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec45655_2355_1_150 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec45655_2355_1_159 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec45655_2355_1_31 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))))

private theorem ec45655_2355_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2355_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add (nat_lit 0) ec45655_2355_1_225) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_494 p u i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2355_1_42 (nat_lit 0) ec45655_2355_1_225 (ec45655_2355_1_496 p u i) (ec45655_2355_1_711 p u i)

private theorem ec45655_2355_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add (nat_lit 0) ec45655_2355_1_225) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_719 p u i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec45655_2355_1_721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_359) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_359 Bool.false (nat_lit 255) (ec45655_2355_1_718 p u i)

private theorem ec45655_2355_1_722 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 2969)) ec45655_2355_1_229) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_229 Bool.true (nat_lit 2969) (ec45655_2355_1_720 p u i)

private theorem ec45655_2355_1_723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec45655_2355_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec45655_2355_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_235 ec45655_2355_1_325) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_714 p u i (ec45655_2355_1_506 p u i)

private theorem ec45655_2355_1_724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_235 ec45655_2355_1_325) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_723 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec45655_2355_1_725 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_379 ec45655_2355_1_308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_632 p u i (ec45655_2355_1_555 p u i)

private theorem ec45655_2355_1_726 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 4)) ec45655_2355_1_360) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_360 Bool.false (nat_lit 4) (ec45655_2355_1_724 p u i)

private theorem ec45655_2355_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_421 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_363 ec45655_2355_1_421) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_363 ec45655_2355_1_421 Bool.false Bool.false (ec45655_2355_1_726 p u i)

private theorem ec45655_2355_1_728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real ec45655_2355_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec45655_2355_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_257 ec45655_2355_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_637 p u i (ec45655_2355_1_561 p u i)

private theorem ec45655_2355_1_729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_257 ec45655_2355_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_728 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec45655_2355_1_730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_362) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_362 Bool.false (nat_lit 255) (ec45655_2355_1_729 p u i)

private theorem ec45655_2355_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_196 p u i) (ec45655_2355_1_219 p))) (Nat.add ec45655_2355_1_272 ec45655_2355_1_274) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_606 p u i (ec45655_2355_1_593 p u i)

private theorem ec45655_2355_1_732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real ec45655_2355_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2355_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_278 ec45655_2355_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_598 p u i (ec45655_2355_1_609 p u i)

private theorem ec45655_2355_1_733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_278 ec45655_2355_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_732 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 8))

private theorem ec45655_2355_1_734 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_282 p u i) ec45655_2355_1_268 → @Eq Real (ec45655_2355_1_282 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_196 p u i) (ec45655_2355_1_219 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_358 ec45655_2355_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_196 p u i) (ec45655_2355_1_219 p)) (ec45655_2355_1_282 p u i) ec45655_2355_1_358 ec45655_2355_1_268 (ec45655_2355_1_731 p u i)

private theorem ec45655_2355_1_735 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_357) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_357 Bool.false (nat_lit 255) (ec45655_2355_1_733 p u i)

private theorem ec45655_2355_1_736 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real ec45655_2355_1_86 ec45655_2355_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_280 ec45655_2355_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_585 p u i (ec45655_2355_1_620 p u i)

private theorem ec45655_2355_1_737 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_280 ec45655_2355_1_262) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_736 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec45655_2355_1_71 Bool.false (nat_lit 1000000) (nat_lit 1) ec45655_2355_1_36)

private theorem ec45655_2355_1_738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_355) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_355 Bool.false (nat_lit 255) (ec45655_2355_1_737 p u i)

private theorem ec45655_2355_1_739 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_166 p i) (ec45655_2355_1_54 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_302 ec45655_2355_1_237) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_547 p u i (ec45655_2355_1_684 p u i)

private theorem ec45655_2355_1_740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_302 ec45655_2355_1_237) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_739 p u i (ec45655_2355_1_66 p i ec45655_2355_1_127 ec45655_2355_1_42 (ec45655_2355_1_166 p i) (ec45655_2355_1_54 p i) (ec45655_2355_1_170 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec45655_2355_1_125 p i) (ec45655_2355_1_54 p i) (ec45655_2355_1_125 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec45655_2355_1_54 p i) ec45655_2355_1_42 (ec45655_2355_1_125 p i) ec45655_2355_1_42 (ec45655_2355_1_125 p i) (ec45655_2355_1_65 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec45655_2355_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec45655_2355_1_125 p i))) (ec45655_2355_1_65 p i)) ec45655_2355_1_158)

private theorem ec45655_2355_1_741 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_412 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_356 ec45655_2355_1_412) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_356 ec45655_2355_1_412 Bool.false Bool.false (ec45655_2355_1_738 p u i)

private theorem ec45655_2355_1_742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 1023)) ec45655_2355_1_350) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_350 Bool.false (nat_lit 1023) (ec45655_2355_1_740 p u i)

private theorem ec45655_2355_1_743 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_282 p u i) ec45655_2355_1_15)) (Nat.add ec45655_2355_1_267 ec45655_2355_1_270) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_616 p u i (ec45655_2355_1_608 p u i)

private theorem ec45655_2355_1_744 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_44 u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_2 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_250 ec45655_2355_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_662 p u i (ec45655_2355_1_572 p u i)

private theorem ec45655_2355_1_745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_250 ec45655_2355_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_744 p u i (ec45655_2355_1_7 u).1

private theorem ec45655_2355_1_746 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_365 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_352 ec45655_2355_1_365) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_352 ec45655_2355_1_365 Bool.false Bool.false (ec45655_2355_1_742 p u i)

private theorem ec45655_2355_1_747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_322 p u i) ec45655_2355_1_254 → @Eq Real (ec45655_2355_1_322 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_282 p u i) ec45655_2355_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_353 ec45655_2355_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_282 p u i) ec45655_2355_1_15) (ec45655_2355_1_322 p u i) ec45655_2355_1_353 ec45655_2355_1_254 (ec45655_2355_1_743 p u i)

private theorem ec45655_2355_1_748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_351 Bool.false (nat_lit 255) (ec45655_2355_1_745 p u i)

private theorem ec45655_2355_1_749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_169 p i) (ec45655_2355_1_109 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_228 ec45655_2355_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_713 p u i (ec45655_2355_1_550 p u i)

private theorem ec45655_2355_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_228 ec45655_2355_1_294) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_749 p u i (ec45655_2355_1_66 p i ec45655_2355_1_129 ec45655_2355_1_18 (ec45655_2355_1_169 p i) (ec45655_2355_1_109 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec45655_2355_1_169 p i)) (ec45655_2355_1_116 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec45655_2355_1_120 Bool.false (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))

private theorem ec45655_2355_1_751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_345) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_345 Bool.false (nat_lit 255) (ec45655_2355_1_750 p u i)

private theorem ec45655_2355_1_752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_364 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_347 ec45655_2355_1_364) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_347 ec45655_2355_1_364 Bool.false Bool.false (ec45655_2355_1_751 p u i)

private theorem ec45655_2355_1_753 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_49 p) (ec45655_2355_1_140 p))) (Nat.add ec45655_2355_1_261 ec45655_2355_1_265) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_633 p u i (ec45655_2355_1_617 p u i)

private theorem ec45655_2355_1_754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real ec45655_2355_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2355_1_37 ec45655_2355_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_375 ec45655_2355_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_675 p u i (ec45655_2355_1_583 p u i)

private theorem ec45655_2355_1_755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_375 ec45655_2355_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_754 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec45655_2355_1_756 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_171 p) ec45655_2355_1_248 → @Eq Real (ec45655_2355_1_171 p) (ec45655_2355_1_68 p (ec45655_2355_1_140 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_346 ec45655_2355_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (ec45655_2355_1_68 p (ec45655_2355_1_140 p)) (ec45655_2355_1_171 p) ec45655_2355_1_346 ec45655_2355_1_248 (ec45655_2355_1_753 p u i)

private theorem ec45655_2355_1_757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_411 Bool.false (nat_lit 255) (ec45655_2355_1_755 p u i)

private theorem ec45655_2355_1_758 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec45655_2355_1_63 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_259 ec45655_2355_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_648 p u i (ec45655_2355_1_618 p u i)

private theorem ec45655_2355_1_759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_259 ec45655_2355_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_758 p u i (ec45655_2355_1_104 p).2.1

private theorem ec45655_2355_1_760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_49 p) ec45655_2355_1_17) (Nat.add ec45655_2355_1_260 ec45655_2355_1_258) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_631 p u i (ec45655_2355_1_635 p u i)

private theorem ec45655_2355_1_761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_344) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_344 Bool.false (nat_lit 255) (ec45655_2355_1_759 p u i)

private theorem ec45655_2355_1_762 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_196 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_173 p i) (ec45655_2355_1_44 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_371 ec45655_2355_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_677 p u i (ec45655_2355_1_600 p u i)

private theorem ec45655_2355_1_763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_371 ec45655_2355_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_762 p u i ((ec45655_2355_1_178 p u i).2.2.2.2.2.2.2.2.2.2.1 (ec45655_2355_1_455 p u hu i))

private theorem ec45655_2355_1_764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_361 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_348 ec45655_2355_1_361) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_348 ec45655_2355_1_361 Bool.false Bool.false (ec45655_2355_1_761 p u i)

private theorem ec45655_2355_1_765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_409) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_409 Bool.false (nat_lit 255) (ec45655_2355_1_763 p u hu i)

private theorem ec45655_2355_1_766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_326 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2355_1_322 p u i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_252 ec45655_2355_1_253) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_656 p u i (ec45655_2355_1_643 p u i)

private theorem ec45655_2355_1_767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_252 ec45655_2355_1_253) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_766 p u i (ec45655_2355_1_321 p u i).1

private theorem ec45655_2355_1_768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_341) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_341 Bool.false (nat_lit 255) (ec45655_2355_1_767 p u i)

private theorem ec45655_2355_1_769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_63 p) (ec45655_2355_1_131 p)) (Nat.add ec45655_2355_1_255 ec45655_2355_1_242) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_642 p u i (ec45655_2355_1_671 p u i)

private theorem ec45655_2355_1_770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_171 p) (ec45655_2355_1_2 u))) (Nat.add ec45655_2355_1_247 ec45655_2355_1_249) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_663 p u i (ec45655_2355_1_654 p u i)

private theorem ec45655_2355_1_771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LT.lt Real Real.instLT (ec45655_2355_1_191 p u) (ec45655_2355_1_326 p u i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_245 ec45655_2355_1_251) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_674 p u i (ec45655_2355_1_651 p u i)

private theorem ec45655_2355_1_772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2355_1_483 p u i) (ec45655_2355_1_191 p u) ec45655_2355_1_246 → @Eq Real (ec45655_2355_1_191 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_171 p) (ec45655_2355_1_2 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_336 ec45655_2355_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_495 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_171 p) (ec45655_2355_1_2 u)) (ec45655_2355_1_191 p u) ec45655_2355_1_336 ec45655_2355_1_246 (ec45655_2355_1_770 p u i)

private theorem ec45655_2355_1_773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_282 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_196 p u i) (ec45655_2355_1_219 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_358 ec45655_2355_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_734 p u i (ec45655_2355_1_615 p u i)

private theorem ec45655_2355_1_774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_373 ec45655_2355_1_368) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_682 p u i (ec45655_2355_1_701 p u i)

private theorem ec45655_2355_1_775 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_110 p i) (ec45655_2355_1_166 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_239 ec45655_2355_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_693 p u i (ec45655_2355_1_692 p u i)

private theorem ec45655_2355_1_776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_239 ec45655_2355_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_775 p u i (ec45655_2355_1_66 p i ec45655_2355_1_21 ec45655_2355_1_127 (ec45655_2355_1_110 p i) (ec45655_2355_1_166 p i) (ec45655_2355_1_117 p i) (ec45655_2355_1_170 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

private theorem ec45655_2355_1_777 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 1023)) ec45655_2355_1_332) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_332 Bool.false (nat_lit 1023) (ec45655_2355_1_776 p u i)

private theorem ec45655_2355_1_778 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_369 ec45655_2355_1_374) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_715 p u i (ec45655_2355_1_695 p u i)

private theorem ec45655_2355_1_779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_109 p i) (ec45655_2355_1_124 p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_238 ec45655_2355_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_708 p u i (ec45655_2355_1_706 p u i)

private theorem ec45655_2355_1_780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_238 ec45655_2355_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_779 p u i (ec45655_2355_1_66 p i ec45655_2355_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec45655_2355_1_21) (ec45655_2355_1_109 p i) (ec45655_2355_1_124 p i) (ec45655_2355_1_116 p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec45655_2355_1_54 p i) (nat_lit 4) ec45655_2355_1_21 (ec45655_2355_1_110 p i) (ec45655_2355_1_117 p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 16) (nat_lit 4) (nat_lit 2) ((by decide +kernel))))

private theorem ec45655_2355_1_781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real ec45655_2355_1_127 ec45655_2355_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_226 ec45655_2355_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_717 p u i (ec45655_2355_1_696 p u i)

private theorem ec45655_2355_1_782 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_226 ec45655_2355_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_781 p u i ec45655_2355_1_158

private theorem ec45655_2355_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_330) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_330 Bool.false (nat_lit 255) (ec45655_2355_1_780 p u i)

private theorem ec45655_2355_1_784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 2969)) ec45655_2355_1_328) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_328 Bool.false (nat_lit 2969) (ec45655_2355_1_782 p u i)

private theorem ec45655_2355_1_785 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_331 ec45655_2355_1_334) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_331 ec45655_2355_1_334 Bool.false Bool.false (ec45655_2355_1_783 p u i)

private theorem ec45655_2355_1_786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_329 ec45655_2355_1_342) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_329 ec45655_2355_1_342 Bool.false Bool.false (ec45655_2355_1_784 p u i)

private theorem ec45655_2355_1_787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_322 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_282 p u i) ec45655_2355_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_353 ec45655_2355_1_254) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_747 p u i (ec45655_2355_1_645 p u i)

private theorem ec45655_2355_1_788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_418 ec45655_2355_1_410) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_607 p u i (ec45655_2355_1_765 p u hu i)

private theorem ec45655_2355_1_789 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_377 ec45655_2355_1_354) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_657 p u i (ec45655_2355_1_748 p u i)

private theorem ec45655_2355_1_790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_438 ec45655_2355_1_429) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_438 ec45655_2355_1_429 Bool.false Bool.false (ec45655_2355_1_788 p u hu i)

private theorem ec45655_2355_1_791 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_413 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_424 ec45655_2355_1_413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_424 ec45655_2355_1_413 Bool.false Bool.false (ec45655_2355_1_789 p u i)

private theorem ec45655_2355_1_792 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_171 p) (ec45655_2355_1_68 p (ec45655_2355_1_140 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_346 ec45655_2355_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_756 p u i (ec45655_2355_1_659 p u i)

private theorem ec45655_2355_1_793 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_346 ec45655_2355_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_792 p u i ((ec45655_2355_1_151 p).2.2.2.2.2.2.1 (ec45655_2355_1_472 p))

private theorem ec45655_2355_1_794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_399 Bool.false (nat_lit 255) (ec45655_2355_1_793 p u i)

private theorem ec45655_2355_1_795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_398 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_400 ec45655_2355_1_398) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_400 ec45655_2355_1_398 Bool.false Bool.false (ec45655_2355_1_794 p u i)

private theorem ec45655_2355_1_796 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_131 p) (ec45655_2355_1_68 p ec45655_2355_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_244 ec45655_2355_1_343) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_681 p u i (ec45655_2355_1_760 p u i)

private theorem ec45655_2355_1_797 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_244 ec45655_2355_1_343) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_796 p u i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2355_1_126 p) (ec45655_2355_1_25 p) Bool.false (nat_lit 4) (nat_lit 1) (ec45655_2355_1_137 p) ((by decide +kernel))).1 (ec45655_2355_1_452 p))

private theorem ec45655_2355_1_798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_397) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_397 Bool.false (nat_lit 255) (ec45655_2355_1_797 p u i)

private theorem ec45655_2355_1_799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_347 ec45655_2355_1_364) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_752 p u i (ec45655_2355_1_721 p u i)

private theorem ec45655_2355_1_800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_352 ec45655_2355_1_365) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_746 p u i (ec45655_2355_1_730 p u i)

private theorem ec45655_2355_1_801 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_381 ec45655_2355_1_425) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_611 p u i (ec45655_2355_1_774 p u i)

private theorem ec45655_2355_1_802 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_191 p u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_171 p) (ec45655_2355_1_2 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_336 ec45655_2355_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_772 p u i (ec45655_2355_1_664 p u i)

private theorem ec45655_2355_1_803 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (ec45655_2355_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_63 p) (ec45655_2355_1_131 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_241 ec45655_2355_1_338) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_688 p u i (ec45655_2355_1_769 p u i)

private theorem ec45655_2355_1_804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_336 ec45655_2355_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_802 p u i ((ec45655_2355_1_175 p u).2.2.2.2.2.2.1 (ec45655_2355_1_473 p u hu))

private theorem ec45655_2355_1_805 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_386) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_386 Bool.false (nat_lit 255) (ec45655_2355_1_804 p u hu i)

private theorem ec45655_2355_1_806 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_241 ec45655_2355_1_338) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_803 p u i ((ec45655_2355_1_145 p).2.2.2.2.2.2.2.2.2.2.1 ((ec45655_2355_1_145 p).1 (ec45655_2355_1_447 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p) (Nat.add ec45655_2355_1_98 ec45655_2355_1_118) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_126 p) (nat_lit 0) (ec45655_2355_1_48 ec45655_2355_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2355_1_187 p)) (ec45655_2355_1_180 p ec45655_2355_1_6 (ec45655_2355_1_126 p) (ec45655_2355_1_87 p) (ec45655_2355_1_182 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2355_1_187 p) ec45655_2355_1_98 ec45655_2355_1_118 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2355_1_187 p) ec45655_2355_1_75 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2355_1_187 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_25 p) (nat_lit 0) ec45655_2355_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2355_1_187 p)) (ec45655_2355_1_181 p (nat_lit 1) (ec45655_2355_1_25 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec45655_2355_1_273 p)) (ec45655_2355_1_452 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2355_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec45655_2355_1_25 p)) (ec45655_2355_1_126 p) ec45655_2355_1_77 ec45655_2355_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2355_1_187 p) (ec45655_2355_1_25 p) ec45655_2355_1_62 (nat_lit 4) (ec45655_2355_1_180 p (nat_lit 1) (ec45655_2355_1_25 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec45655_2355_1_273 p))) (ec45655_2355_1_181 p ec45655_2355_1_6 (ec45655_2355_1_126 p) (ec45655_2355_1_87 p) (ec45655_2355_1_182 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2355_1_126 p) (ec45655_2355_1_25 p) Bool.false (nat_lit 4) (nat_lit 0) (ec45655_2355_1_137 p)))))))

private theorem ec45655_2355_1_807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ (nat_lit 255)) ec45655_2355_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i ec45655_2355_1_383 Bool.false (nat_lit 255) (ec45655_2355_1_806 p u i)

private theorem ec45655_2355_1_808 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_356 ec45655_2355_1_412) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_741 p u i (ec45655_2355_1_757 p u i)

private theorem ec45655_2355_1_809 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_430 ec45655_2355_1_437) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_430 ec45655_2355_1_437 Bool.false Bool.false (ec45655_2355_1_808 p u i)

private theorem ec45655_2355_1_810 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_348 ec45655_2355_1_361) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_764 p u i (ec45655_2355_1_735 p u i)

private theorem ec45655_2355_1_811 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_427 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_420 ec45655_2355_1_427) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_420 ec45655_2355_1_427 Bool.false Bool.false (ec45655_2355_1_810 p u i)

private theorem ec45655_2355_1_812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_424 ec45655_2355_1_413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_791 p u i (ec45655_2355_1_725 p u i)

private theorem ec45655_2355_1_813 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_446 ec45655_2355_1_460) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_446 ec45655_2355_1_460 Bool.false Bool.false (ec45655_2355_1_812 p u i)

private theorem ec45655_2355_1_814 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_363 ec45655_2355_1_421) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_727 p u i (ec45655_2355_1_799 p u i)

private theorem ec45655_2355_1_815 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_329 ec45655_2355_1_342) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_786 p u i (ec45655_2355_1_768 p u i)

private theorem ec45655_2355_1_816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_331 ec45655_2355_1_334) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_785 p u i (ec45655_2355_1_777 p u i)

private theorem ec45655_2355_1_817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_422 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_404 ec45655_2355_1_422) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_404 ec45655_2355_1_422 Bool.false Bool.false (ec45655_2355_1_816 p u i)

private theorem ec45655_2355_1_818 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_434 ec45655_2355_1_432) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_710 p u i (ec45655_2355_1_814 p u i)

private theorem ec45655_2355_1_819 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_420 ec45655_2355_1_427) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_811 p u i (ec45655_2355_1_778 p u i)

private theorem ec45655_2355_1_820 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_400 ec45655_2355_1_398) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_795 p u i (ec45655_2355_1_798 p u i)

private theorem ec45655_2355_1_821 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_430 ec45655_2355_1_437) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_809 p u i (ec45655_2355_1_801 p u i)

private theorem ec45655_2355_1_822 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_404 ec45655_2355_1_422) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_817 p u i (ec45655_2355_1_800 p u i)

private theorem ec45655_2355_1_823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_439 ec45655_2355_1_459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_439 ec45655_2355_1_459 Bool.false Bool.false (ec45655_2355_1_822 p u i)

private theorem ec45655_2355_1_824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_438 ec45655_2355_1_429) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_790 p u hu i (ec45655_2355_1_820 p u i)

private theorem ec45655_2355_1_825 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_463 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_461 ec45655_2355_1_463) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_461 ec45655_2355_1_463 Bool.false Bool.true (ec45655_2355_1_824 p u hu i)

private theorem ec45655_2355_1_826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_446 ec45655_2355_1_460) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_813 p u i (ec45655_2355_1_818 p u i)

private theorem ec45655_2355_1_827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_439 ec45655_2355_1_459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_823 p u i (ec45655_2355_1_821 p u i)

private theorem ec45655_2355_1_828 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) ec45655_2355_1_501 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add ec45655_2355_1_476 ec45655_2355_1_501) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i ec45655_2355_1_476 ec45655_2355_1_501 Bool.false Bool.true (ec45655_2355_1_827 p u i)

private theorem ec45655_2355_1_831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_499 p u i

private theorem ec45655_2355_1_832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_32 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_391 p u i

private theorem ec45655_2355_1_835 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_194 p u i) (ec45655_2355_1_216 p)) (ec45655_2355_1_301 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_451 p u i

private theorem ec45655_2355_1_837 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_392 p u i

private theorem ec45655_2355_1_838 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_32 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_393 p u i

private theorem ec45655_2355_1_839 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2355_1_483 p u i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_497 p u i

private theorem ec45655_2355_1_841 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2355_1_279 p u i) ec45655_2355_1_130) (ec45655_2355_1_279 p u i) Bool.false (nat_lit 1) (nat_lit 8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_333 p u i

private theorem ec45655_2355_1_843 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) ec45655_2355_1_10 (ec45655_2355_1_327 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_441 p u i

private theorem ec45655_2355_1_845 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), Not (@LE.le Real Real.instLE (ec45655_2355_1_323 p u i) (ec45655_2355_1_185 p u)) → @LT.lt Real Real.instLT (ec45655_2355_1_829 p u) (ec45655_2355_1_830 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (h : Not (@LE.le Real Real.instLE (ec45655_2355_1_323 p u i) (ec45655_2355_1_185 p u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec45655_2355_1_830 p u i) (ec45655_2355_1_829 p u) h

private theorem ec45655_2355_1_846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), Not (@LE.le Real Real.instLE (ec45655_2355_1_323 p u i) (ec45655_2355_1_185 p u)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_836 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (h : Not (@LE.le Real Real.instLE (ec45655_2355_1_323 p u i) (ec45655_2355_1_185 p u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i) (Nat.add ec45655_2355_1_97 ec45655_2355_1_113) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_836 p u i) (nat_lit 0) (ec45655_2355_1_40 ec45655_2355_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2355_1_834 p u i)) (ec45655_2355_1_838 p u i ec45655_2355_1_10 (ec45655_2355_1_836 p u i) (ec45655_2355_1_833 p u i) (ec45655_2355_1_837 p u i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2355_1_834 p u i) ec45655_2355_1_97 ec45655_2355_1_113 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2355_1_834 p u i) ec45655_2355_1_84 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2355_1_834 p u i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_840 p u i) (nat_lit 0) ec45655_2355_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2355_1_834 p u i)) (ec45655_2355_1_832 p u i (nat_lit 1) (ec45655_2355_1_840 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec45655_2355_1_843 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec45655_2355_1_840 p u i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec45655_2355_1_840 p u i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec45655_2355_1_830 p u i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_321 p u i).2.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_829 p u) (ec45655_2355_1_830 p u i) ((ec45655_2355_1_175 p u).1 ((ec45655_2355_1_151 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)).1 ((ec45655_2355_1_102 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero u hu)) (ec45655_2355_1_845 p u i h)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_2355_1_834 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec45655_2355_1_840 p u i)) (ec45655_2355_1_836 p u i) ec45655_2355_1_73 ec45655_2355_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2355_1_834 p u i) (ec45655_2355_1_840 p u i) ec45655_2355_1_55 (nat_lit 8) (ec45655_2355_1_838 p u i (nat_lit 1) (ec45655_2355_1_840 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec45655_2355_1_843 p u i))) (ec45655_2355_1_832 p u i ec45655_2355_1_10 (ec45655_2355_1_836 p u i) (ec45655_2355_1_833 p u i) (ec45655_2355_1_837 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2355_1_840 p u i) (ec45655_2355_1_836 p u i) Bool.false (nat_lit 1) (nat_lit 7) (ec45655_2355_1_841 p u i))))

private theorem ec45655_2355_1_847 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), Not (@LE.le Real Real.instLE (ec45655_2355_1_323 p u i) (ec45655_2355_1_185 p u)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (h : Not (@LE.le Real Real.instLE (ec45655_2355_1_323 p u i) (ec45655_2355_1_185 p u))) ↦ ec45655_2355_1_509 p u i (ec45655_2355_1_511 p u i (ec45655_2355_1_831 p u i ec45655_2355_1_469 ec45655_2355_1_478 Bool.true Bool.false (ec45655_2355_1_831 p u i ec45655_2355_1_444 ec45655_2355_1_450 Bool.true Bool.false (ec45655_2355_1_831 p u i ec45655_2355_1_426 ec45655_2355_1_408 Bool.true Bool.false (ec45655_2355_1_831 p u i ec45655_2355_1_415 ec45655_2355_1_232 Bool.false Bool.true (ec45655_2355_1_839 p u i ec45655_2355_1_414 Bool.false (nat_lit 255) (ec45655_2355_1_630 p u i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2355_1_123 p) (ec45655_2355_1_143 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec45655_2355_1_201 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec45655_2355_1_201 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec45655_2355_1_205 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_204 p).2.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec45655_2355_1_205 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec45655_2355_1_205 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec45655_2355_1_842 p u i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2355_1_844 p u i) (ec45655_2355_1_205 p)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_844 p u i) (ec45655_2355_1_455 p u hu i))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2355_1_836 p u i) (ec45655_2355_1_842 p u i) (ec45655_2355_1_846 p u hu i h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec45655_2355_1_836 p u i) (ec45655_2355_1_842 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec45655_2355_1_844 p u i) (ec45655_2355_1_216 p) (ec45655_2355_1_205 p) (ec45655_2355_1_836 p u i) (ec45655_2355_1_842 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec45655_2355_1_200 p u i (ec45655_2355_1_216 p)) (ec45655_2355_1_836 p u i) (ec45655_2355_1_301 p u i) (ec45655_2355_1_835 p u i) (ec45655_2355_1_835 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec45655_2355_1_842 p u i)) (ec45655_2355_1_340 p))))))))))) (ec45655_2355_1_722 p u i)) (ec45655_2355_1_815 p u i)) (ec45655_2355_1_819 p u i)) (ec45655_2355_1_826 p u i)) (ec45655_2355_1_828 p u i (ec45655_2355_1_825 p u hu i (ec45655_2355_1_831 p u i ec45655_2355_1_423 ec45655_2355_1_449 Bool.true Bool.false (ec45655_2355_1_831 p u i ec45655_2355_1_339 ec45655_2355_1_389 Bool.true Bool.false (ec45655_2355_1_839 p u i ec45655_2355_1_337 Bool.true (nat_lit 255) (ec45655_2355_1_771 p u i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec45655_2355_1_829 p u) (ec45655_2355_1_830 p u i) (ec45655_2355_1_845 p u i h) (ec45655_2355_1_473 p u hu)))) (ec45655_2355_1_805 p u hu i)) (ec45655_2355_1_831 p u i ec45655_2355_1_402 ec45655_2355_1_431 Bool.false Bool.false (ec45655_2355_1_839 p u i ec45655_2355_1_401 Bool.false (nat_lit 255) (ec45655_2355_1_787 p u i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2355_1_840 p u i) (ec45655_2355_1_836 p u i) Bool.false (nat_lit 1) (nat_lit 8) (ec45655_2355_1_841 p u i) ((by decide +kernel))).1 (ec45655_2355_1_846 p u hu i h)))) (ec45655_2355_1_831 p u i ec45655_2355_1_406 ec45655_2355_1_387 Bool.false Bool.false (ec45655_2355_1_839 p u i ec45655_2355_1_405 Bool.false (nat_lit 255) (ec45655_2355_1_773 p u i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2355_1_193 p u i) (ec45655_2355_1_215 p)).2.2.2.2.2.2.2.2.2.2.1 (ec45655_2355_1_846 p u hu i h)))) (ec45655_2355_1_807 p u i))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem inv_freq_le_q846_oai {u : ℝ} (hu : 0 < u) (i : Fin p.B) :
    (freq p u i)⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec45655_2355_1_323 p u i) (ec45655_2355_1_185 p u)) (ec45655_2355_1_847 p u hu i))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.inv_freq_le_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.inv_freq_le_q846_oai
